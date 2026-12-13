import ASL.Step
import ASL.DecodeSharedBindings
import ASL.PlatformStore
import ASL.Transport

namespace BinaryLCM.Reference
open BinaryLCM.ASL Arm64
set_option maxRecDepth 25000

/-- Link the interpreted helper procedures against the selected XML registry.
A missing symbol or a different body fails before fetching an instruction. -/
noncomputable def linkedTick (library : XML.Element) (s : State) : Option State := by
  classical
  exact if SharedBindings.Resolves library then do
    let w ← Platform.fetch s
    executeWord Platform.exec w s
  else none

/-- The reference machine runs against the explicitly named Arm library. -/
noncomputable def tick : Tick := linkedTick SharedDocument.tree0

theorem empty_library_faults (s : State) :
    linkedTick (.element "instructionsection" [] "" "" 0 0 (some [])) s = none := by
  classical
  simp [linkedTick,SharedBindings.empty_rejected]

theorem tick_unfold (s : State) : tick s =
    (Platform.fetch s).bind (fun w => executeWord Platform.exec w s) := by
  classical
  simp [tick,linkedTick,SharedBindings.resolves_official]

private theorem splitSites : ∀ i : Fin 41,
    (isMultiply (CoreLanguage.fileAt i) = true ↔ i.val ∈ Multiply.sites) ∧
    (isPlatform (CoreLanguage.fileAt i) = true ↔ i.val = 34 ∨ i.val = 40) ∧
    (CoreLanguage.usesCore i = true ↔
      i.val ∉ Multiply.sites ∧ i.val ≠ 34 ∧ i.val ≠ 40) := by decide

/-- Every live reference instruction, over arbitrary scratch state and initial
buffer, has exactly the application successor. The certified trace supplies any
store's address. Checking the store guard here excludes faulting successors. -/
theorem step_agrees : LiveAgreement tick := by
  intro f s live rep writable slots image
  let i : Fin 41 := ⟨f.pc,live⟩
  obtain ⟨d,_,hd,_,_,_,_⟩ := xml_decode_parameters i
  have hsmall : BinaryLCM.ASL.decode (loadedWord i).toNat = some d := (XMLChecks.all_sites i).symm.trans hd
  have hf : d.file = CoreLanguage.fileAt i := by simpa [hsmall] using CoreLanguage.files_checked i
  rw [tick_unfold]
  rw [Platform.fetch_at i image rep.pc]
  change executeWord Platform.exec (loadedWord i) (project s) = _
  rw [executeWord_at i d hsmall]
  change dispatch Platform.exec d (Local.frozenEnv i) (project s) = some (project (execInstPure (instruction i) s))
  obtain ⟨hm,hp,hc⟩ := splitSites i
  by_cases isM : i.val ∈ Multiply.sites
  · exact dispatch_mul (hf ▸ hm.mpr isM) _ _ _ (Multiply.sites_agree _ isM d hsmall s) _
  have notM : isMultiply d.file = false := by
    rw [hf]; exact Bool.eq_false_iff.mpr fun h => isM (hm.mp h)
  by_cases isP : i.val = 34 ∨ i.val = 40
  · have ip : isPlatform d.file = true := hf ▸ hp.mpr isP
    simp only [dispatch,notM,Bool.false_eq_true,ite_false,ip,ite_true]
    rcases isP with st | ret
    · have hh : f.pc = 34 := st
      obtain ⟨k,hk⟩ := slots (f.x4 + (f.x0 <<< 3), f.x11) (by simp [Fast.emit,hh])
      have ef : d.file = "str_reg_gen.xml" := by simpa only [st,CoreLanguage.fileAt] using hf
      have ea : s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = slot k := by
        change s.regs.regs 4#5 + (s.regs.regs 0#5 <<< 3) = _
        rw [rep.x4,rep.x0]; exact hk
      have hw := writable (f.x4 + (f.x0 <<< 3), f.x11) (by simp [Fast.emit,hh])
      rw [st]
      exact Platform.exec_34_project d ef s k ea (hk ▸ hw)
    · have ef : d.file = "ret.xml" := by simpa only [ret,CoreLanguage.fileAt] using hf
      rw [ret]; exact Platform.exec_40_project d ef s
  · have notP : isPlatform d.file = false := by
      rw [hf]; exact Bool.eq_false_iff.mpr fun h => isP (hp.mp h)
    simp only [dispatch,notM,notP,Bool.false_eq_true,ite_false]
    exact CoreLanguage.sites_agree i (hc.mpr ⟨isM,fun h => isP (.inl h),fun h => isP (.inr h)⟩) d hsmall s

theorem producer_correct (s : State) (h : ValidEntry s) :
    ∃ t, Post tick s t ∧ readback t = reference := transfer step_agrees s h

theorem fixed_output_eq : ∃ t, Post tick (project initialCpu) t ∧ readback t = reference :=
  producer_correct _ initialEntry

/-- The bound is obtained from the actual run. Fuel exhaustion and an architectural
fault both prevent runCall from returning the stated result. -/
theorem actual_termination (s : State) (h : ValidEntry s) :
    ∃ t n, runCall tick n (some s) = some t ∧ Post tick s t ∧ readback t = reference := by
  obtain ⟨t,post,hout⟩ := producer_correct s h
  obtain ⟨n,hn⟩ := post.returns.terminates
  exact ⟨t,n,hn,post,hout⟩

end BinaryLCM.Reference

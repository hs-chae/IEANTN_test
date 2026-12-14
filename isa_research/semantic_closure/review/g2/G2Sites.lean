import G2Fetch
import LCMClosure.Reference

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private theorem instruction_ids : ∀ i : Fin 41, FreshTransfer.dmInstr i = instruction i :=
  by decide +kernel

private theorem families : ∀ i : Fin 41,
    (isMultiply (CoreLanguage.fileAt i) = true ↔ i.val ∈ Multiply.sites) ∧
    (isPlatform (CoreLanguage.fileAt i) = true ↔ i.val = 34 ∨ i.val = 40) ∧
    (CoreLanguage.usesCore i = true ↔ i.val ∉ Multiply.sites ∧ i.val ≠ 34 ∧ i.val ≠ 40) :=
  by decide +kernel

/-- The actual XML decoding, unbounded source-local elaboration and dispatch
    act on the bytes of each non-store instruction, even when relocated. -/
theorem xml_execution (i : Fin 41) (integer : i.val ≠ 34) (s : Cpu) :
    executeWord Platform.exec (loadedWord i) (Reference.project s) =
      some (Reference.project (execInstPure (FreshTransfer.dmInstr i) s)) := by
  obtain ⟨d,_,hd,_,_,_,_⟩ := xml_decode_parameters i
  have dec := (XMLChecks.all_sites i).symm.trans hd
  have file : d.file = CoreLanguage.fileAt i := by simpa [dec] using CoreLanguage.files_checked i
  rw [executeWord_at i d dec,instruction_ids]
  obtain ⟨hm,hp,hc⟩ := families i
  by_cases m : i.val ∈ Multiply.sites
  · exact dispatch_mul (file ▸ hm.mpr m) _ _ _ (Multiply.sites_agree _ m d dec s) _
  have nonm : isMultiply d.file = false := by rw [file]; exact Bool.eq_false_iff.mpr fun h => m (hm.mp h)
  by_cases ret : i.val = 40
  · have yes : isPlatform d.file = true := file ▸ hp.mpr (.inr ret)
    simp only [dispatch,nonm,Bool.false_eq_true,ite_false,yes,ite_true]
    have f : d.file = "ret.xml" := by simpa only [ret,CoreLanguage.fileAt] using file
    rw [ret]; exact Platform.exec_40_project d f s
  · have no : isPlatform d.file = false := by
      rw [file]; exact Bool.eq_false_iff.mpr fun h => (hp.mp h).elim integer ret
    simp only [dispatch,nonm,no,Bool.false_eq_true,ite_false]
    exact CoreLanguage.sites_agree i (hc.mpr ⟨m,integer,ret⟩) d dec s

private def isStore : FreshA64.Instr → Bool
  | .strReg .. => true
  | _ => false

private theorem stores : ∀ i : Fin 41, isStore (FreshTransfer.freshInstr i) = true ↔ i.val = 34 :=
  by decide +kernel

private theorem no_write (i : FreshA64.Instr) (absent : isStore i ≠ true) (s : FreshA64.State) :
    (FreshA64.eval i s.pc s.regs s.sp s.flags).store = none := by
  cases i <;> simp_all [isStore,FreshA64.eval,FreshA64.Effect.putX,FreshA64.Effect.putBase]
  all_goals split <;> rfl

/-- Two checked machines on arbitrary related GPRs, SP, NZCV, SIMD and all byte
    addresses. The mapped four-byte fetch is the sole success condition for all
    40 non-store instruction sites. Neither PC nor any register is fixed. -/
theorem nonstore_edges (i : Fin 41) (integer : i.val ≠ 34) (s : Cpu)
    (x : FreshA64.State) (rel : ArchitecturalEq (FreshTransfer.project s) x) (align : Bool)
    (raw : s.mem.read32 s.pc = loadedWord i) :
    let d := execInstPure (FreshTransfer.dmInstr i) s
    let v := FreshA64.exec (FreshTransfer.freshInstr i) x
    (AslClosure.tick (Reference.project s) = if CheckedDivision.FetchOK s then some (Reference.project d) else none) ∧
    (FreshA64.stepIn (translatedMap s.mem align) x = if CheckedDivision.FetchOK s then some v else none) ∧
    ArchitecturalEq (FreshTransfer.project d) v ∧
    FreshTransfer.extra d = FreshTransfer.extra s ∧ d.mem.perm = s.mem.perm := by
  have xmlWord : (Reference.project s).mem.fetch32 (Reference.project s).pc = loadedWord i :=
    (Reference.load32_project s.mem s.pc).trans raw
  have decode := (FreshTransfer.decodes i).2.1
  have image : FreshA64.fetch x.mem x.pc = FreshTransfer.raw i := by
    apply UInt32.toBitVec_inj.mp
    rw [←rel.pc,←rel.bytes]
    exact ((FreshTransfer.fetch_bytes s.mem s.pc).symm.trans raw).trans (words i).symm
  have effect := no_write _ (fun h => integer ((stores i).mp h)) x
  obtain ⟨result,extra,perm⟩ := FreshTransfer.agree_at i s (fun h => (integer h).elim)
  refine ⟨?_,?_,?_,extra,perm⟩
  · rw [source_tick,xmlWord,xml_execution i integer]
    simp only [projected_fetch]
  · have pc : x.pc = UInt64.ofBitVec s.pc := rel.pc.symm
    have guard : (x.pc.toNat % 4 != 0 || !FreshA64.permitted (translatedMap s.mem align).executable x.pc 4) = false ↔
        CheckedDivision.FetchOK s := by simp [pc,executable_range,CheckedDivision.FetchOK]
    unfold FreshA64.stepIn
    rw [image,decode]
    simp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases c : (x.pc.toNat % 4 != 0 || !FreshA64.permitted (translatedMap s.mem align).executable x.pc 4) with
    | false => rw [ite_eq_left (guard.mp c)]; rfl
    | true =>
      have bad : ¬CheckedDivision.FetchOK s := fun h => Bool.noConfusion (c.symm.trans (guard.mpr h))
      rw [ite_eq_right bad]; rfl
  · rw [result]
    exact ArchitecturalEq.executed rel decode

#print axioms xml_execution
#print axioms nonstore_edges
end G2Review

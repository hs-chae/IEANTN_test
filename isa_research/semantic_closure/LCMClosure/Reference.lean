import AslClosure.Machine
import Transfer.Application
import LCMClosure.RawStore

namespace LCMClosure
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL

theorem sites : ∀ i : Fin 41, (FreshTransfer.site i).toBitVec = BinaryLCM.site i :=
  by decide +kernel

theorem words : ∀ i : Fin 41, (FreshTransfer.raw i).toBitVec = loadedWord i :=
  by decide +kernel

private theorem instructions : ∀ i : Fin 41, FreshTransfer.dmInstr i = instruction i :=
  by decide +kernel

theorem slots (j : Fin 512) : (FreshTransfer.slot j).toBitVec = BinaryLCM.slot j := by
  change (0x420008#64 + BitVec.ofNat 64 (8 * j.val)) = _
  rfl

private theorem families : ∀ i : Fin 41,
    (isMultiply (CoreLanguage.fileAt i) = true ↔ i.val ∈ Multiply.sites) ∧
    (isPlatform (CoreLanguage.fileAt i) = true ↔ i.val = 34 ∨ i.val = 40) ∧
    (CoreLanguage.usesCore i = true ↔ i.val ∉ Multiply.sites ∧ i.val ≠ 34 ∧ i.val ≠ 40) :=
  by decide +kernel

/-- Local commutation over arbitrary original registers, flags and memory. Only the
    fetched bytes, permissions and the independent slot bound are required. -/
theorem reference_edge (i : Fin 41) (s : Cpu) (hp : s.pc = BinaryLCM.site i)
    (raw : s.mem.read32 s.pc = loadedWord i) (fetch : s.mem.canExec s.pc 4 = true)
    (store : i.val = 34 → ∃ k : Fin 512,
      s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = BinaryLCM.slot k ∧
      s.mem.canWrite (BinaryLCM.slot k) 8 = true) :
    AslClosure.tick (Reference.project s) =
      some (Reference.project (execInstPure (FreshTransfer.dmInstr i) s)) := by
  rw [AslClosure.tick_eq, LanguageReference.tick_eq, Reference.tick_unfold, instructions]
  have hpc : (Reference.project s).pc = BinaryLCM.site i := hp
  have acc : (Reference.project s).mem.accessible .fetch (Reference.project s).pc 4 = true :=
    (accessible_fetch_project s.mem s.pc 4).trans fetch
  rw [Platform.fetch_eq _ (hpc ▸ (Platform.sitePlatform i).1)
    (hpc ▸ (Platform.sitePlatform i).2) acc]
  change executeWord Platform.exec ((projectMemory s.mem).fetch32 s.pc) _ = _
  rw [load32_project,raw]
  obtain ⟨d,_,hd,_,_,_,_⟩ := xml_decode_parameters i
  have dec := (XMLChecks.all_sites i).symm.trans hd
  have file : d.file = CoreLanguage.fileAt i := by simpa [dec] using CoreLanguage.files_checked i
  rw [executeWord_at i d dec]
  obtain ⟨hm,hp',hc⟩ := families i
  by_cases m : i.val ∈ Multiply.sites
  · exact dispatch_mul (file ▸ hm.mpr m) _ _ _ (Multiply.sites_agree _ m d dec s) _
  have nonm : isMultiply d.file = false := by
    rw [file]; exact Bool.eq_false_iff.mpr fun h => m (hm.mp h)
  by_cases p : i.val = 34 ∨ i.val = 40
  · have yes : isPlatform d.file = true := file ▸ hp'.mpr p
    simp only [dispatch, nonm, Bool.false_eq_true, ite_false, yes, ite_true]
    rcases p with st | ret
    · obtain ⟨j,addr,ok⟩ := store st
      have f : d.file = "str_reg_gen.xml" := by simpa only [st,CoreLanguage.fileAt] using file
      rw [st]; exact Platform.exec_34_project d f s j addr ok
    · have f : d.file = "ret.xml" := by simpa only [ret,CoreLanguage.fileAt] using file
      rw [ret]; exact Platform.exec_40_project d f s
  · have no : isPlatform d.file = false := by
      rw [file]; exact Bool.eq_false_iff.mpr fun h => p (hp'.mp h)
    simp only [dispatch,nonm,no,Bool.false_eq_true,ite_false]
    exact CoreLanguage.sites_agree i (hc.mpr ⟨m,fun h => p (.inl h),fun h => p (.inr h)⟩) d dec s

abbrev Edge (f : Reference.State → Option Reference.State) := ∀ (i : Fin 41) (s : Cpu),
  s.pc = BinaryLCM.site i → s.mem.read32 s.pc = loadedWord i → s.mem.canExec s.pc 4 = true →
  (i.val = 34 → ∃ k : Fin 512, s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = BinaryLCM.slot k ∧
    s.mem.canWrite (BinaryLCM.slot k) 8 = true) →
  f (Reference.project s) = some (Reference.project (execInstPure (FreshTransfer.dmInstr i) s))

abbrev Flow (f : Reference.State → Option Reference.State) := ∀ {a b : FreshA64.State},
  FreshTransfer.SitePath FreshA64.Application.stop a b →
  ∀ s : Cpu, FreshTransfer.project s = a → FreshTransfer.Grants s.mem →
    ∃ t : Cpu, Reference.FirstReturn f (Reference.project t) (some (Reference.project s)) ∧
      FreshTransfer.project t = b ∧ FreshTransfer.extra t = FreshTransfer.extra s ∧ t.mem.perm = s.mem.perm

/-- One raw edge, including the independent architectural result and the
    permission frame needed for all subsequent instructions. -/
theorem projected_next (f : Reference.State → Option Reference.State) (edge : Edge f)
    (i : Fin 41) (s : Cpu) (g : FreshTransfer.Grants s.mem)
    (pc : (FreshTransfer.project s).pc = FreshTransfer.site i)
    (image : FreshA64.fetch (FreshTransfer.project s).mem (FreshTransfer.project s).pc = FreshTransfer.raw i)
    (store : i.val = 34 → ∃ k : Fin 512,
      (FreshTransfer.project s).regs 4 + ((FreshTransfer.project s).regs 0 <<< 3) = FreshTransfer.slot k) :
    f (Reference.project s) = some (Reference.project (execInstPure (FreshTransfer.dmInstr i) s)) ∧
      FreshTransfer.AgreeAt i s := by
  have pc' : s.pc = (FreshTransfer.site i).toBitVec := congrArg UInt64.toBitVec pc
  have raw : s.mem.read32 s.pc = loadedWord i :=
    (FreshTransfer.fetch_bytes s.mem s.pc).trans ((congrArg UInt32.toBitVec image).trans (words i))
  have acc : s.mem.canExec s.pc 4 = true := pc' ▸ g.code i
  have bound : i.val = 34 → ∃ k : Fin 512,
      s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3) = BinaryLCM.slot k ∧
      s.mem.canWrite (BinaryLCM.slot k) 8 = true := by
    intro hv
    obtain ⟨k,hk⟩ := store hv
    exact ⟨k,(congrArg UInt64.toBitVec hk).trans (slots k), (slots k) ▸ g.output k⟩
  have ok : FreshTransfer.StoreOK i s := by
    intro h
    obtain ⟨k,eq,grant⟩ := bound h
    exact eq ▸ grant
  have agrees : FreshTransfer.AgreeAt i s := by
    by_cases st : i.val = 34
    · exact st ▸ Store.primecover_store s (st ▸ ok)
    · exact FreshTransfer.agree_at i s ok
  exact ⟨edge i s (pc'.trans (sites i)) raw acc bound, agrees⟩

/-- Lift the independent raw first-return path through any independently proved
    family of all 41 local instruction edges. -/
theorem follow_edges (f : Reference.State → Option Reference.State) (edge : Edge f) : Flow f := by
  intro a b h s rel g
  induction h generalizing s with
  | done a hit =>
    exact ⟨s, .here (congrArg UInt64.toBitVec ((congrArg FreshA64.State.pc rel).trans hit)),rel,rfl,rfl⟩
  | next i live pc image store tail ih =>
    subst_vars
    obtain ⟨step,e,extra,perm⟩ := projected_next f edge i s g pc image store
    obtain ⟨t,rest,final,frame,protection⟩ := ih _ e (g.transport perm)
    refine ⟨t,.step _ (fun eq => live (congrArg UInt64.ofBitVec eq)) ?_,final,frame.trans extra,protection.trans perm⟩
    rw [step]
    exact rest

theorem follow {a b : FreshA64.State}
    (h : FreshTransfer.SitePath FreshA64.Application.stop a b)
    (s : Cpu) (rel : FreshTransfer.project s = a) (g : FreshTransfer.Grants s.mem) :
    ∃ t : Cpu, Reference.FirstReturn AslClosure.tick (Reference.project t)
      (some (Reference.project s)) ∧ FreshTransfer.project t = b ∧
      FreshTransfer.extra t = FreshTransfer.extra s ∧ t.mem.perm = s.mem.perm :=
  follow_edges AslClosure.tick reference_edge h s rel g

end LCMClosure

import G2StoreSite
import LCMClosure.RawStep

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure

set_option maxHeartbeats 4000000
set_option maxRecDepth 65000

abbrev target (s : Cpu) := Store.address s 4 0 true
def DataOK (s : Cpu) :=
  (target s).toNat % 8 = 0 ∧ (target s).toNat + 8 ≤ 2^48 ∧ s.mem.canWrite (target s) 8 = true
instance (s : Cpu) : Decidable (DataOK s) := by unfold DataOK; infer_instance

private theorem aligned_eight (a : Address) : Platform.aligned a 8 = true ↔ a.toNat % 8 = 0 := by
  simp only [Platform.aligned, beq_iff_eq]; omega

private theorem represented_data (s : Cpu) :
    (Platform.aligned (Platform.storeAddress (Reference.project s)) 8 &&
      Platform.fitsPA (Platform.storeAddress (Reference.project s)) 8 &&
      (Reference.project s).mem.accessible .write (Platform.storeAddress (Reference.project s)) 8) = true ↔ DataOK s := by
  have target_eq : Platform.storeAddress (Reference.project s) = target s := rfl
  rw [target_eq]
  simp only [Bool.and_eq_true,aligned_eight,Platform.fitsPA,decide_eq_true_eq]
  change ((_ ∧ (target s).toNat+8 ≤ 2^48) ∧ (projectMemory s.mem).accessible .write (target s) 8=true) ↔ _
  rw [accessible_write_project]
  unfold DataOK; tauto

private theorem stored (s : Cpu) (ok : DataOK s) :
    ((Reference.project s).store64 (Platform.storeAddress (Reference.project s)) ((Reference.project s).readX 11)).advance =
      Reference.project (execInstPure (FreshTransfer.dmInstr 34) s) := by
  have use := ok.2.2
  change _ = Reference.project (execInstPure (Store.instruction 4 0 11 true) s)
  rw [Store.native]
  rw [ite_eq_right (fun h => (by decide : (4 : BitVec 5) ≠ 31#5) h.1), ite_eq_left use]
  rw [Reference.project_advance, Reference.project_store64]
  rfl

theorem checked_store (s : Cpu) (x : FreshA64.State)
    (rel : ArchitecturalEq (FreshTransfer.project s) x) (raw : s.mem.read32 s.pc = loadedWord 34) :
    let u := execInstPure (FreshTransfer.dmInstr 34) s
    let v := FreshA64.exec (FreshTransfer.freshInstr 34) x
    let allowed := CheckedDivision.FetchOK s ∧ DataOK s
    (AslClosure.tick (Reference.project s) = if allowed then some (Reference.project u) else none) ∧
    (FreshA64.stepIn (translatedMap s.mem true) x = if allowed then some v else none) ∧
    (allowed → ArchitecturalEq (FreshTransfer.project u) v ∧ FreshTransfer.extra u = FreshTransfer.extra s ∧
      u.mem.perm = s.mem.perm) := by
  dsimp only
  have img : (Reference.project s).mem.fetch32 (Reference.project s).pc = loadedWord 34 :=
    (load32_project s.mem s.pc).trans raw
  have ind := Store.checked_step s x rel true 4 0 11 1 (show s.mem.read32 s.pc = Store.word 4 0 11 1 from raw)
  have guard : (s.pc.toNat % 4 = 0 ∧ s.pc.toNat+4 ≤ 2^48 ∧ s.mem.canExec s.pc 4 = true ∧
    4#5 ≠ 31#5 ∧ (true = false ∨ (target s).toNat % 8 = 0) ∧
    (target s).toNat+8 ≤ 2^48 ∧ s.mem.canWrite (target s) 8 = true) ↔ CheckedDivision.FetchOK s ∧ DataOK s := by
      unfold CheckedDivision.FetchOK DataOK
      simp only [show (4#5 ≠ 31#5) = True by decide,true_and,Bool.true_eq_false,false_or]
      tauto
  refine ⟨?_,?_,?_⟩
  · rw [fetched_store _ img]
    simp only [projected_fetch,represented_data]
    by_cases fg : CheckedDivision.FetchOK s <;> by_cases ok : DataOK s <;> simp [fg,ok]
    exact stored s ok
  · by_cases allow : CheckedDivision.FetchOK s ∧ DataOK s
    · rw [ite_eq_left allow]; exact ind.trans (ite_eq_left (guard.mpr allow))
    · rw [ite_eq_right allow]; exact ind.trans (ite_eq_right (fun k => allow (guard.mp k)))
  · intro ok
    obtain ⟨same,side,perm⟩ := Store.primecover_store s (fun _ => ok.2.2.2)
    rw [same]
    exact ⟨ArchitecturalEq.executed rel (FreshTransfer.decodes 34).2.1,side,perm⟩

/-- The complete 41-site theorem with the fixed source data-alignment policy.
    Site 34 uses the general eight-byte write guard at every target address. -/
theorem all_sites (i : Fin 41) (s : Cpu) (x : FreshA64.State) (rel : ArchitecturalEq (FreshTransfer.project s) x)
    (raw : s.mem.read32 s.pc = loadedWord i) :
    let u := execInstPure (FreshTransfer.dmInstr i) s
    let v := FreshA64.exec (FreshTransfer.freshInstr i) x
    let allowed := CheckedDivision.FetchOK s ∧ (i.val ≠ 34 ∨ DataOK s)
    (AslClosure.tick (Reference.project s) = if allowed then some (Reference.project u) else none) ∧
    (FreshA64.stepIn (translatedMap s.mem true) x = if allowed then some v else none) ∧
    (allowed → ArchitecturalEq (FreshTransfer.project u) v ∧ FreshTransfer.extra u = FreshTransfer.extra s ∧
      u.mem.perm = s.mem.perm) := by
  by_cases atStore : i.val = 34
  · have eq : i = 34 := Fin.ext atStore
    subst i
    simpa using checked_store s x rel raw
  · obtain ⟨src,ind,match_,side,perm⟩ := nonstore_edges i atStore s x rel true raw
    simpa [atStore] using And.intro src (And.intro ind
      (show CheckedDivision.FetchOK s → _ from fun _ => And.intro match_ (And.intro side perm)))

#print axioms checked_store
#print axioms all_sites
end G2Review

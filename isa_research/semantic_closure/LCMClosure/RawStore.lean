import LCMClosure.IndependentStore
namespace LCMClosure.Store
open Arm64
variable {O V : Type} [VmMeta V]

/-- All original operands yield a unique word; aliasing among register values is allowed. -/
theorem encoding_injective (n m t n' m' t' : BitVec 5) (k k' : BitVec 1) :
    word n m t k = word n' m' t' k' ↔ n = n' ∧ m = m' ∧ t = t' ∧ k = k' := by
  constructor
  · intro eq
    have fields (lo width : Nat) := congrArg (fun w : BitVec 32 => w.extractLsb' lo width) eq
    refine ⟨?_,?_,?_,?_⟩
    · have read (n m t : BitVec 5) (k : BitVec 1) :
          (word n m t k).extractLsb' 5 5 = n := by unfold word; bv_normalize
      exact (read ..).symm.trans ((fields 5 5).trans (read ..))
    · have read (n m t : BitVec 5) (k : BitVec 1) :
          (word n m t k).extractLsb' 16 5 = m := by unfold word; bv_normalize
      exact (read ..).symm.trans ((fields 16 5).trans (read ..))
    · have read (n m t : BitVec 5) (k : BitVec 1) :
          (word n m t k).extractLsb' 0 5 = t := by unfold word; bv_normalize
      exact (read ..).symm.trans ((fields 0 5).trans (read ..))
    · have read (n m t : BitVec 5) (k : BitVec 1) :
          (word n m t k).extractLsb' 12 1 = k := by unfold word; bv_normalize
      exact (read ..).symm.trans ((fields 12 1).trans (read ..))
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

omit [VmMeta V] in
private theorem different_pc (s : CpuState O V) (msg : String) (n m t : BitVec 5) (k : Bool) :
    FreshTransfer.project (s.setStatus (.Exception msg)) ≠
      FreshA64.exec (.strReg t.toNat n.toNat m.toNat k) (FreshTransfer.project s) := by
  intro eq
  have pc := congrArg (fun u : FreshA64.State => u.pc.toBitVec) eq
  change s.pc = s.pc + 4#64 at pc
  have contra := congrArg (fun x => x - s.pc) pc
  change s.pc - s.pc = (s.pc + 4#64) - s.pc at contra
  rw [BitVec.sub_self,BitVec.add_comm s.pc,BitVec.add_sub_cancel] at contra
  exact (by decide : (0#64) ≠ 4#64) contra

/-- Exact raw decoder / unguarded executor correspondence, with the mismatching
    states classified by the original permission predicate. The independent
    checked platform entry point adds flat-map and fetch conditions separately. -/
theorem raw_project_iff (s : CpuState O V) (n m t : BitVec 5) (k : BitVec 1) :
    (decode (word n m t k)).map (fun i => FreshTransfer.project (execInstPure i s)) =
      (FreshA64.decode (.ofBitVec (word n m t k))).map (fun i => FreshA64.exec i (FreshTransfer.project s)) ↔
      n ≠ 31#5 ∧ s.mem.canWrite (address s n m (k.getLsbD 0)) 8 = true := by
  rw [native_decode, independent_decode]
  by_cases h : n = 31#5
  · simp [h]
  · rw [ite_eq_right h, Option.map_some, Option.map_some, Option.some.injEq]
    constructor
    · intro eq
      refine ⟨h,?_⟩
      cases grant : s.mem.canWrite (address s n m (k.getLsbD 0)) 8
      · rw [native] at eq
        simp only [h,false_and,ite_false,grant,Bool.false_eq_true] at eq
        exact (different_pc s "permission fault" n m t _ eq).elim
      · rfl
    · rintro ⟨_,grant⟩
      exact (allowed s n m t _ (fun eq => False.elim (h eq)) grant).1

/-- All 31*32*32*2 common decodes use the real raw words and the correct full
    memory successor. Both representations also agree on the unmodified original
    permissions. This form supplies the actual application store proof. -/
theorem granted_raw (s : CpuState O V) (n m t : BitVec 5) (k : BitVec 1)
    (base : n ≠ 31#5) (grant : s.mem.canWrite (address s n m (k.getLsbD 0)) 8 = true) :
    FreshTransfer.project (execInstPure (instruction n m t (k.getLsbD 0)) s) =
      FreshA64.exec (.strReg t.toNat n.toNat m.toNat (k.getLsbD 0)) (FreshTransfer.project s) ∧
    FreshTransfer.extra (execInstPure (instruction n m t (k.getLsbD 0)) s) = FreshTransfer.extra s ∧
    (execInstPure (instruction n m t (k.getLsbD 0)) s).mem.perm = s.mem.perm := by
  have raw := (raw_project_iff s n m t k).2 ⟨base,grant⟩
  rw [native_decode, independent_decode, ite_eq_right base,Option.map_some,Option.map_some,Option.some.injEq] at raw
  refine ⟨raw,?_,(allowed s n m t _ (fun eq => False.elim (base eq)) grant).2⟩
  rw [native]
  simp only [base,false_and,ite_false,grant,ite_true]
  rfl

theorem primecover_store (s : CpuState O V) (ok : FreshTransfer.StoreOK 34 s) : FreshTransfer.AgreeAt 34 s :=
  granted_raw s 4 0 11 1 (by decide) (ok rfl)
end LCMClosure.Store

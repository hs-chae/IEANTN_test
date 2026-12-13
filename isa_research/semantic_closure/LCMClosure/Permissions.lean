import LCMClosure.RawStore
import LCMClosure.StateRelation

namespace LCMClosure
open Arm64
variable {V O : Type} [VmMeta V]

omit [VmMeta V] in
theorem all_permissions (m : Mem V) (test : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    (List.range n).all (fun j => test (m.perm (a + (BitVec.ofNat 64 j)))) =
      m.allPerm test a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.all_cons, List.all_map, Mem.allPerm]
    simp only [BitVec.add_zero]
    congr 1
    rw [←ih]
    apply congrArg (List.all (List.range n))
    funext j
    change test (m.perm (a + BitVec.ofNat 64 (j+1))) = test (m.perm (a+1 + BitVec.ofNat 64 j))
    rw [BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 j),BitVec.add_assoc]
    rfl

theorem writable_range (m : Mem V) (align : Bool) (a : BitVec 64) (n : Nat) :
    FreshA64.permitted (translatedMap m align).writable (.ofBitVec a) n =
      (decide (a.toNat+n ≤ 2^48) && m.canWrite a n) := by
  unfold FreshA64.permitted Mem.canWrite
  apply congrArg (fun b => decide (a.toNat+n ≤ 2^48) && b)
  exact all_permissions m (fun p => p.w && !p.x) a n

theorem executable_range (m : Mem V) (align : Bool) (a : BitVec 64) (n : Nat) :
    FreshA64.permitted (translatedMap m align).executable (.ofBitVec a) n =
      (decide (a.toNat+n ≤ 2^48) && m.canExec a n) := by
  unfold FreshA64.permitted Mem.canExec
  apply congrArg (fun b => decide (a.toNat+n ≤ 2^48) && b)
  exact all_permissions m (fun p => p.x) a n

/-- Complete checked-store permission partition, with actual represented permissions
    and explicit physical-width and optional data-alignment complements. -/
theorem store_guard (m : Mem V) (align : Bool) (a value : BitVec 64) :
    FreshA64.storePermitted (translatedMap m align) (some (.ofBitVec a,.ofBitVec value)) = true ↔
      (align = false ∨ a.toNat % 8 = 0) ∧ a.toNat+8 ≤ 2^48 ∧ m.canWrite a 8 = true := by
  rw [FreshA64.storePermitted,writable_range]
  simp [translatedMap,Bool.and_eq_true,Bool.or_eq_true]

end LCMClosure

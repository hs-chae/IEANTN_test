import OriginalClosure.Logical
import Mathlib.Tactic.FinCases

namespace OriginalClosure.Logical
open Arm64
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Element width in the 2019 DecodeBitMasks rule, with size 1 marking an
    unallocated zero-length prefix. Independent of the original mask constructor. -/
def elementWidth (N : Bool) (s : BitVec 6) : Nat :=
  if N then 64 else 2 ^ (63-s.toNat).log2

/-- Periodic set of bit positions as in the original HOL decode_bitmask. Logical
    immediates consume only the WMask result of Arm's pair of decoded masks. -/
def periodicBits (N : Bool) (s r : BitVec 6) : BitVec 64 :=
  let width := elementWidth N s
  let positions := List.ofFn (fun j : Fin 64 => decide ((j.val+r.toNat) % width ≤ s.toNat % width))
  (BitVec.ofBoolListLE positions).cast (by simp [positions])

/-- A split by the 64 possible size/length controls keeps kernel reduction local.
    Rotation is universally quantified within each block. No machine state or
    execution traces occur in this finite certificate. -/
def maskRow (N : Bool) (s : BitVec 6) : Bool :=
  (List.range 64).all fun ri =>
    let r := BitVec.ofNat 6 ri
    !allocated true N s || decodeBitMasksVal N s r == periodicBits N s r

theorem row_sound {N : Bool} {s r : BitVec 6} (checked : maskRow N s = true) (valid : allocated true N s = true) :
    decodeBitMasksVal N s r = periodicBits N s r := by
  have h := List.all_eq_true.mp checked r.toNat (List.mem_range.mpr r.isLt)
  simpa [valid] using h

/-- Each checked block covers one Boolean precision field and eight size controls.
    Their block numbers partition all 128 possibilities by quotient and remainder. -/
def block (N : Bool) (q : Nat) : Bool :=
  (List.range 8).all (fun j => maskRow N (.ofNat 6 (8*q+j)))

private theorem blocks (N : Bool) (q : Nat) (hq : q < 8) : block N q = true := by
  interval_cases q <;> cases N <;> decide +kernel

theorem mask_for_all (N : Bool) (s r : BitVec 6) (valid : allocated true N s = true) :
    decodeBitMasksVal N s r = periodicBits N s r := by
  have lt : s.toNat < 64 := s.isLt
  let q : Fin 8 := ⟨s.toNat/8,by omega⟩
  have row := List.all_eq_true.mp (blocks N q.val q.isLt) (s.toNat%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have idx : 8*q.val+s.toNat%8 = s.toNat := by dsimp [q]; omega
  change maskRow N (BitVec.ofNat 6 (8*q.val+s.toNat%8)) = true at row
  rw [idx] at row
  exact row_sound (by simpa using row) valid

end OriginalClosure.Logical

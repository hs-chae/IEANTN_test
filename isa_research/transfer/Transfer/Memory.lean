/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Projection

namespace FreshTransfer
open Arm64
variable {V : Type} [VmMeta V]

private theorem write8_byte (m : Mem V) (a q : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 q = if q = a then v else m.read8 q := by
  by_cases h : q = a <;> simp [h, Mem.read8, Mem.write8]

private theorem off_iff (q : UInt64) (a : BitVec 64) (j : Nat) (hj : j < 2^64) :
    q.toBitVec = a + (BitVec.ofNat 64 j) ↔ (q - UInt64.ofBitVec a).toNat = j := by
  change _ ↔ (q.toBitVec - a).toNat = j
  constructor
  · intro he
    rw [he, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
  · intro he
    have eq : q.toBitVec - a = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
    rw [← eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem bytes_write64 (m : Mem V) (a v : BitVec 64) :
    bytes (m.write64 a v) = FreshA64.write64 (bytes m) (.ofBitVec a) (.ofBitVec v) := by
  funext q
  simp only [bytes, Mem.write64, write8_byte, FreshA64.write64, FreshA64.byteAt]
  let k := (q - UInt64.ofBitVec a).toNat
  have H (j : Nat) (hj : j < 8) : q.toBitVec = a + BitVec.ofNat 64 j ↔ k = j :=
    off_iff q a j (by omega)
  simp only [H 0 (by decide), H 1 (by decide), H 2 (by decide), H 3 (by decide),
    H 4 (by decide), H 5 (by decide), H 6 (by decide), H 7 (by decide)]
  change _ = if k < 8 then _ else _
  by_cases hk : k < 8
  · obtain h | h | h | h | h | h | h | h :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals simp [h, show (q - UInt64.ofBitVec a).toNat = k from rfl]
  · rw [ite_eq_right hk]
    apply congrArg UInt8.ofBitVec
    repeat' split
    all_goals first | rfl | omega

private theorem perm_write8 (m : Mem V) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm = m.perm := by
  funext q
  by_cases h : q = a
  · subst q
    simp [Mem.perm, Mem.write8]
    cases e : m.cells a with
    | none => rfl
    | some c => rcases c with ⟨u,b⟩; cases u <;> rfl
  · simp [Mem.perm, Mem.write8, h]

theorem perm_write64 (m : Mem V) (a v : BitVec 64) :
    (m.write64 a v).perm = m.perm := by
  simp only [Mem.write64, perm_write8]

omit [VmMeta V] in
theorem allPerm_congr (m m' : Mem V) (e : m.perm = m'.perm)
    (test : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm test a n = m'.allPerm test a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.allPerm, e, ih]

omit [VmMeta V] in
theorem read64_bytes (m : Mem V) (a : BitVec 64) :
    (FreshA64.read64 (bytes m) (.ofBitVec a)).toBitVec = m.read64 a := by
  simp only [FreshA64.read64, bytes, Mem.read64, BitVec.add_zero]
  rfl

end FreshTransfer

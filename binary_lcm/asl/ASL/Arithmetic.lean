/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.Syntax

namespace BinaryLCM.ASL.IntegerReader

/-- Invariant after visiting indices `[0, j)`. This does not assume `UInt` is `toNat`. -/
theorem lowBits_loop {k : Nat} (x : BitVec (Width k)) (j : Nat) (bound : j ≤ Width k) :
    iterate x addBit 0 j = some ((x.toNat % 2^j : Nat) : Int) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    have inRange : j < Width k := by omega
    rw [iterate, ih (by omega)]
    rw [Nat.mod_pow_succ (x := x.toNat) (b := 2) (k := j)]
    simp [addBit, Action.eval, Index.read, guard, inRange, Expr.eval, Atom.eval]
    have bit := Nat.mod_two_eq_zero_or_one (x.toNat / 2^j)
    change (if x.toNat.testBit j then some _ else some _) = _
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases bit with h | h <;>
      have hi := congrArg Int.ofNat h <;>
      simp at hi <;> simp [h, hi]

theorem uint_run {k} (x : BitVec (Width k)) :
    runBlock x 0 uintProgram.body = some (x.toNat : Int) := by
  have h := lowBits_loop x (Width k) (Nat.le_refl _)
  simp [uintProgram, runBlock, Stmt.eval, h, Nat.mod_eq_of_lt x.isLt]

theorem sint_run {k} (x : BitVec (Width k)) :
    runBlock x 0 sintProgram.body = some x.toInt := by
  have hu := lowBits_loop x (Width k) (Nat.le_refl _)
  simp only [sintProgram, runBlock, Stmt.eval, hu, Nat.mod_eq_of_lt x.isLt]
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]
  simp [subtractSign, Action.eval, Index.read, Expr.eval, Atom.eval, Width, guard]; split <;> rfl

theorem uint_evaluates (raw : String) (h : Source raw .uint uintProgram) (x : BitVec (Width k)) :
    Evaluates raw .uint x (x.toNat : Int) := ⟨_, h, block_iff.mp (uint_run x)⟩

theorem sint_evaluates (raw : String) (h : Source raw .sint sintProgram) (x : BitVec (Width k)) :
    Evaluates raw .sint x x.toInt := ⟨_, h, block_iff.mp (sint_run x)⟩

/-- Completeness of each result includes all successful executions of any accepted parse. -/
theorem uint_iff (h : Source raw .uint uintProgram) (x : BitVec (Width k)) (v : Int) :
    Evaluates raw .uint x v ↔ v = (x.toNat : Int) := by
  constructor
  · rintro ⟨p, hp, hv⟩
    cases source_functional hp h
    exact Option.some.inj ((block_iff.mpr hv).symm.trans (uint_run x))
  · rintro rfl; exact uint_evaluates _ h x

theorem sint_iff (h : Source raw .sint sintProgram) (x : BitVec (Width k)) (v : Int) :
    Evaluates raw .sint x v ↔ v = x.toInt := by
  constructor
  · rintro ⟨p, hp, hv⟩
    cases source_functional hp h
    exact Option.some.inj ((block_iff.mpr hv).symm.trans (sint_run x))
  · rintro rfl; exact sint_evaluates _ h x

end BinaryLCM.ASL.IntegerReader

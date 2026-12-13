/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.ArithmeticMeaning
import ProofLib.BV.Flags

namespace BinaryLCM.ASL.Carry
open Arm64 AtomSep

private def signedWide (x y : BitVec 64) (c : Bool) : BitVec 65 :=
  (if c then 1#65 else 0#65) + (y.signExtend 65 + x.signExtend 65)

private theorem signedWide_exact (x y : BitVec 64) (c : Bool) :
    (signedWide x y c).toInt = x.toInt + y.toInt + c.toNat := by
  have hcin : (if c then 1#65 else 0#65) = BitVec.ofInt 65 (c.toNat : Int) := by cases c <;> rfl
  unfold signedWide
  rw [hcin, BitVec.signExtend, BitVec.signExtend, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  have lx := BitVec.le_toInt x
  have ly := BitVec.le_toInt y
  have ux := BitVec.toInt_lt (x := x)
  have uy := BitVec.toInt_lt (x := y)
  have hc : (c.toNat : Int) ≤ 1 := by cases c <;> decide
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

private theorem discardedSign (v : BitVec 65) :
    decide ((v.truncate 64).toInt ≠ v.toInt) = (v.msb != (v.truncate 64).msb) := by
  rw [← BitVec.toInt_signExtend_of_le (x := v.truncate 64) (v := 65) (by decide)]
  simp only [ne_eq, BitVec.toInt_inj]
  have he : (v.truncate 64).signExtend 65 = v ↔ v.msb = (v.truncate 64).msb := by
    constructor
    · intro h
      have hv := congrArg BitVec.msb h
      simpa [BitVec.msb_signExtend] using hv.symm
    · intro h
      ext i hi
      rw [BitVec.getElem_signExtend]
      by_cases ilow : i < 64
      · simp [ilow, BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem hi]
      · have : i = 64 := by omega
        subst i
        simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] using h.symm
  simp only [he]
  cases v.msb <;> cases (v.truncate 64).msb <;> rfl

private theorem signedWide_low (x y : BitVec 64) (c : Bool) :
    (signedWide x y c).truncate 64 = adcVal x y c := by
  have lo (v : BitVec 64) : (v.signExtend 65).setWidth 64 = v := by
    ext i hi
    simp [BitVec.getElem_setWidth, hi, BitVec.getElem_signExtend, show i < 65 by omega]
  unfold signedWide adcVal AddWithCarry
  dsimp only
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide : 64 ≤ 65), lo]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]

/-- Encode the four independent DeepMind state bits in the order of the source tuple. -/
def encodeDM (v : BitVec 64 × PState) : BitVec 64 × BitVec 4 :=
  (v.1, pack v.2.n v.2.z v.2.c v.2.v)

theorem formula_eq_dm (x y : BitVec 64) (c : Bool) :
    formula x y c = encodeDM (Arm64.AddWithCarry64 x y c) := by
  let u := x.toNat + y.toNat + c.toNat
  have hu : (u : Int) = (x.toNat : Int) + y.toNat + c.toNat := by simp [u]
  have hr : BitVec.ofInt 64 (u : Int) = adcVal x y c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, adcVal_toNat_eq]
  have hcarry := adc_toNat_carry x y c
  have hc : decide (((adcVal x y c).toNat : Int) ≠ (u : Int)) = (adcPState x y c).c := by
    cases he : (adcPState x y c).c <;> simp [he] at hcarry <;> simp [u] <;> omega
  have hv := discardedSign (signedWide x y c)
  rw [signedWide_exact, signedWide_low] at hv
  unfold formula
  dsimp only
  rw [← hu, hr, hc, hv]
  rfl

/-- All 64-bit operands and both carry inputs: every result of the complete parsed helper
matches the return value and all four flags of the baseline evaluator, and it exists. -/
theorem official_dm64 (x y : BitVec 64) (c : Bool) (out : BitVec 64 × BitVec 4) :
    Official x y c out ↔ out = encodeDM (Arm64.AddWithCarry64 x y c) := by
  rw [official_iff, formula_eq_dm]

#print axioms official_dm64
end BinaryLCM.ASL.Carry

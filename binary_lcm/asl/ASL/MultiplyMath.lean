/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.ArithmeticMeaning
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor

namespace BinaryLCM.ASL.Multiply
open Lexer Carry

inductive Direction | down | up deriving DecidableEq
private def direction : String → Option Direction
  | "RoundDown" => some .down | "RoundUp" => some .up | _ => none
private def castMode : String → Option Mode
  | "UInt" => some .unsigned | "SInt" => some .signed | _ => none

/-- The two rounding primitives have signatures in the release. The formal interpretation
of their names is integer floor and ceiling. The call order comes from `RoundTowardsZero`. -/
def roundCalls : Option (Direction × Direction) := do
  guard (lines Inputs.roundDown == [(0,["integer","RoundDown","(","real","x",")",";"])])
  guard (lines Inputs.roundUp == [(0,["integer","RoundUp","(","real","x",")",";"])])
  let [(0,["integer","RoundTowardsZero","(","real","x",")"]), (4,
    ["return","if","x","=","=","0.0","then","0","else","if","x",">","=","0.0","then",p,"(","x",")","else",n,"(","x",")",";"])] := lines Inputs.roundTowardsZero | none
  return (← direction p, ← direction n)

def intCalls : Option (Mode × Mode) := do
  let [(0,["integer","Int","(","bits","(","N",")","x",",","boolean","unsigned",")"]),
    (4,["result","=","if","unsigned","then",u,"(","x",")","else",s,"(","x",")",";"]),
    (4,["return","result",";"])] := lines Inputs.intHelper | none
  return (← castMode u, ← castMode s)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem round_source : roundCalls = some (.down,.up) := by decide +kernel
theorem int_source : intCalls = some (.unsigned,.signed) := by decide +kernel

/-- An invocation of the source `Int` function executes its selected underlying reader. -/
def IntCall (unsigned : Bool) (w : BitVec 64) (i : Int) : Prop := ∃ u s : Mode,
  intCalls = some (u,s) ∧ Casts (if unsigned then u else s) ⟨63,w⟩ i

def integer (unsigned : Bool) (w : BitVec 64) : Int := if unsigned then w.toNat else w.toInt

theorem intCall_iff (u : Bool) (w : BitVec 64) (i : Int) : IntCall u w i ↔ i = integer u w := by
  cases u <;> simp [IntCall, int_source, casts_iff, castValue, integer]

noncomputable def realRound (dir : Direction) (r : ℝ) : Int := match dir with
  | .down => ⌊r⌋ | .up => ⌈r⌉

/-- Real division is used only after testing the denominator. Inputs `a,b` are exact
integers and `Real` is the canonical coercion into the ordered field of real numbers. -/
def RealRatio (a b : Int) (v : Int) : Prop := ∃ p n : Direction,
  roundCalls = some (p,n) ∧ b ≠ 0 ∧
  let q := (a : ℝ) / (b : ℝ)
  v = if q = 0 then 0 else if 0 ≤ q then realRound p q else realRound n q

def ratio (a b : Int) : Option Int :=
  if b = 0 then none else
    let q := (a : ℚ) / (b : ℚ)
    some (if q = 0 then 0 else if 0 ≤ q then ⌊q⌋ else ⌈q⌉)

/-- Exact rational evaluation is sound and complete for the real ASL expression, including
negative numerators and denominators and nonintegral quotients. -/
theorem ratio_iff (a b : Int) (v : Int) : ratio a b = some v ↔ RealRatio a b v := by
  let q := (a : ℚ) / (b : ℚ)
  have hcast : (q : ℝ) = (a : ℝ) / (b : ℝ) := by simp [q]
  by_cases hb : b = 0
  · simp [RealRatio, ratio, round_source, hb]
  · have same (r : ℚ) :
        (if (r : ℝ) = 0 then 0 else if 0 ≤ (r : ℝ) then realRound .down r else realRound .up r) =
          (if r = 0 then 0 else if 0 ≤ r then ⌊r⌋ else ⌈r⌉) := by
        simp only [Rat.cast_eq_zero, Rat.cast_nonneg, realRound, Rat.floor_cast, Rat.ceil_cast]
    have expand : RealRatio a b v ↔ v = (if (q : ℝ) = 0 then 0 else if 0 ≤ (q : ℝ)
          then realRound .down q else realRound .up q) := by
      constructor
      · rintro ⟨p,n,h,_,hv⟩
        have hp := Option.some.inj (h.symm.trans round_source)
        cases hp
        simpa only [hcast] using hv
      · intro h
        exact ⟨_,_,round_source,hb,by simpa only [hcast] using h⟩
    rw [expand, same q]
    simp only [ratio, if_neg hb, Option.some.injEq]
    exact eq_comm


noncomputable def referenceRatio (a b : Int) : Option Int := do
  let (p,n) ← roundCalls
  if b = 0 then none else
    let q := (a : ℝ) / (b : ℝ)
    some (if q = 0 then 0 else if 0 ≤ q then realRound p q else realRound n q)

theorem referenceRatio_iff (a b v : Int) : referenceRatio a b = some v ↔ RealRatio a b v := by
  by_cases hb : b = 0 <;> simp [referenceRatio, RealRatio, round_source, hb, eq_comm]

theorem referenceRatio_eq : referenceRatio = ratio := by
  funext a b
  apply Option.ext
  intro v
  exact (referenceRatio_iff a b v).trans (ratio_iff a b v).symm

@[simp] theorem ratio_nat (a b : Nat) (hb : b ≠ 0) : ratio a b = some (↑(a/b) : Int) := by
  have bpos : (0:ℚ) < (b:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have qpos : 0 ≤ (a:ℚ)/(b:ℚ) := div_nonneg (by exact_mod_cast Nat.zero_le a) bpos.le
  by_cases ha : a = 0
  · simp [ratio, ha, hb]
  · simp [ratio, hb, ha, qpos, Rat.floor_natCast_div_natCast]

end BinaryLCM.ASL.Multiply

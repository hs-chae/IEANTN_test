import SemanticFP.Arithmetic

namespace SemanticFP
open Arm

/-- The actual format/exponent bound. Both quantities are exact, unrounded
rationals. The final test excludes a carry into exponent field 2047, including
the tie at the upper overflow boundary. It mentions neither evaluator. -/
def InRange (v : ℚ) : Prop :=
  v = 0 ∨ (-1022 ≤ exponent v ∧ exponent v ≤ 1023 ∧
    (exponent v < 1023 ∨ roundMantissa (v/pow2 (exponent v)*2^52) ≠ 2^53))

def admissible (op : Operator) (x y : UInt64) : Prop :=
  ∃ a b, unpack64 x = some a ∧ unpack64 y = some b ∧
    match op with
    | .mul => InRange (a.magnitude*b.magnitude)
    | .div => b.magnitude ≠ 0 ∧ InRange (a.magnitude/b.magnitude)
    | .add => InRange |a.real + signed b.sign b.magnitude|
    | .sub => InRange |a.real + signed (!b.sign) b.magnitude|

theorem range_iff_return (neg : Bool) (m : ℚ) :
    InRange m ↔ ∃ r, round64 neg m = some r := by
  unfold InRange round64
  by_cases z : m=0
  · simp [z]
  simp only [z,ite_false,false_or]
  by_cases h : exponent m < -1022 ∨ 1023 < exponent m
  · simp [h]; omega
  simp only [h,ite_false]
  split_ifs <;> simp_all <;> omega

theorem admitted_iff_return (op : Operator) (x y : UInt64) :
    admissible op x y ↔ ∃ r, binary64 op x y = some r := by
  unfold admissible binary64
  cases ha : unpack64 x <;> cases hb : unpack64 y <;> simp [Option.bind_eq_bind]
  next a b =>
    cases op <;> simp only [calculate]
    · simpa using range_iff_return _ _
    · simpa using range_iff_return _ _
    · simpa using range_iff_return _ _
    · by_cases z : b.magnitude=0
      · simp [z]
      · simpa [z] using range_iff_return (xor a.sign b.sign) (a.magnitude/b.magnitude)

/-- An execution on which the independently specified operand constraints hold
before each step, carrying the state on to the next instruction. -/
inductive Path {S : Type} (step : S → Option S) (valid : S → Prop) : ℕ → S → S → Prop
  | stop (s) : Path step valid 0 s s
  | next {s u t n} : valid s → step s = some u → Path step valid n u t →
      Path step valid (n+1) s t

def run {S : Type} (step : S → Option S) : ℕ → S → Option S
  | 0,s => some s
  | n+1,s => (step s).bind (run step n)

theorem checkedPath {S : Type} {old step : S → Option S} {valid : S → Prop}
    (lift : ∀ s t, old s = some t → valid s ∧ step s = some t)
    {n : ℕ} {s t : S} (h : run old n s = some t) : Path step valid n s t := by
  induction n generalizing s with
  | zero =>
    simp [run] at h
    subst t
    exact .stop s
  | succ n ih =>
    cases e : old s with
    | none => simp [run,e] at h
    | some u =>
      obtain ⟨ok,ref⟩ := lift s u e
      exact .next ok ref (ih (by simpa [run,e] using h))

end SemanticFP

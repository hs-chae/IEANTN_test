/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import IEANTN.Vocabulary.SignedArithmetic
import Mathlib.Tactic

/-! Private proof development. BFKNW2608.01498v1 Proposition15 is retained as a
literal external analytic contract. Lemma21's existing reciprocal mass suffices
for the third-power zero sum: no additional zero-spacing or numerical premise.
The actual reciprocal-prime observable is different from the log-weighted A.
-/
noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real IEANTN.SignedArithmetic

noncomputable def lambda (x : ℝ) : ℝ := ∑ p ∈ primes x, (p : ℝ)⁻¹
noncomputable def mertensConstant : ℝ := Real.eulerMascheroniConstant +
  ∑' p : ℕ, if p.Prime then Real.log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ else 0
noncomputable def cubicWeight (s : PaperZero) : ℝ :=
  (zeroMultiplicity s : ℝ) / |s.val.im| ^ 3
noncomputable def cubicMass : ℝ := ∑' s : PaperZero, cubicWeight s
noncomputable def J2 (x : ℝ) : ℝ :=
  ∑' s : PaperZero, (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / |s.val.im| ^ 3
noncomputable def r1 (x : ℝ) : ℝ :=
  2 * x ^ (-(1 / 2 : ℝ)) + (3 / 2 : ℝ) * x ^ (-(2 / 3 : ℝ)) +
    (5 / 4 : ℝ) * x ^ (-(4 / 5 : ℝ))
noncomputable def r2 (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * x ^ (-(3 / 4 : ℝ)) + (6 / 5 : ℝ) * x ^ (-(5 / 6 : ℝ)) +
    (10 / 9 : ℝ) * x ^ (-(9 / 10 : ℝ))
noncomputable def remainder (x : ℝ) : ℝ :=
  ((Real.log x + 1) / (Real.log x) ^ 2) *
    ((100000002 / 100000000 : ℝ) * r1 x + (94 / 100 : ℝ) * r2 x) +
    (218 / 100 : ℝ) / (x * Real.log x)

/-- Literal BFKNW Prop15, Eq59--63, all x≥2. Both J sums count both signs and
actual multiplicities. This claim is NOT proved here and is a named hypothesis. -/
def SourceBFKNW15 : Prop := ∀ x : ℝ, 2 ≤ x →
  |lambda x - Real.log (Real.log x) - mertensConstant| ≤
    |Chebyshev.theta x - x| / (x * Real.log x) +
      ((Real.log x + 1) / (Real.log x) ^ 2) * J1 x +
      ((Real.log x + 4) / (Real.log x) ^ 3) * J2 x + remainder x

def SourceBFKNW21 : Prop := Summable reciprocalWeight ∧ reciprocalMass ≤ 0.04620999

/-- The generic comparison also handles the zero ordinate (both divisions are
zero) and a zero multiplicity. No reciprocal-totalization argument excludes them. -/
theorem cubic_le_square {m : ℕ} {y : ℝ} (h : (m : ℝ) / y ^ 2 < 1) :
    (m : ℝ) / |y| ^ 3 ≤ (m : ℝ) / y ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  by_cases hm : m = 0
  · simp [hm]
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hm2 : (m : ℝ) < y ^ 2 := (div_lt_one hy2).mp h
  have habs : 1 ≤ |y| := by nlinarith [sq_abs y, abs_nonneg y]
  have hc : y ^ 2 ≤ |y| ^ 3 := by
    calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
         _ ≤ |y| ^ 2 * |y| := by nlinarith [mul_nonneg (sq_nonneg |y|) (sub_nonneg.mpr habs)]
         _ = |y| ^ 3 := by ring
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hy2 hc

theorem cubic_weight_le (h21 : SourceBFKNW21) (s : PaperZero) :
    cubicWeight s ≤ reciprocalWeight s := by
  apply cubic_le_square
  have hw : reciprocalWeight s ≤ reciprocalMass :=
    h21.1.le_tsum s (fun t _ => by unfold reciprocalWeight; positivity)
  have hc : reciprocalMass < 1 := lt_of_le_of_lt h21.2 (by norm_num)
  exact lt_of_le_of_lt hw hc

theorem cubic_summable (h21 : SourceBFKNW21) : Summable cubicWeight := by
  exact Summable.of_nonneg_of_le (fun s => by unfold cubicWeight; positivity)
    (cubic_weight_le h21) h21.1

theorem cubic_mass_le (h21 : SourceBFKNW21) : cubicMass ≤ reciprocalMass := by
  exact (cubic_summable h21).tsum_le_tsum (cubic_weight_le h21) h21.1

theorem paperZero_re (hRH : RiemannHypothesis) (s : PaperZero) : s.val.re = 1 / 2 := by
  apply hRH s.val s.property.2.2.2
  · rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    norm_num at hr
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [s.property.1]
  · intro hn
    have hr := congrArg Complex.re hn
    norm_num at hr
    linarith [s.property.2.1]

theorem J1_eq_mass_div_sqrt (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    J1 x = reciprocalMass / Real.sqrt x := by
  have he : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  unfold J1 reciprocalMass
  calc (∑' s : PaperZero, (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / s.val.im ^ 2) =
      ∑' s : PaperZero, reciprocalWeight s * (Real.sqrt x)⁻¹ := by
        apply tsum_congr
        intro s
        rw [paperZero_re hRH s, he]
        unfold reciprocalWeight
        ring
    _ = (∑' s : PaperZero, reciprocalWeight s) * (Real.sqrt x)⁻¹ := tsum_mul_right
    _ = (∑' s : PaperZero, reciprocalWeight s) / Real.sqrt x := by ring

theorem J2_eq_mass_div_sqrt (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    J2 x = cubicMass / Real.sqrt x := by
  have he : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  unfold J2 cubicMass
  calc (∑' s : PaperZero, (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / |s.val.im| ^ 3) =
      ∑' s : PaperZero, cubicWeight s * (Real.sqrt x)⁻¹ := by
        apply tsum_congr
        intro s
        rw [paperZero_re hRH s, he]
        unfold cubicWeight
        ring
    _ = (∑' s : PaperZero, cubicWeight s) * (Real.sqrt x)⁻¹ := tsum_mul_right
    _ = (∑' s : PaperZero, cubicWeight s) / Real.sqrt x := by ring

theorem J2_summable (h21 : SourceBFKNW21) (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun s : PaperZero =>
      (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / |s.val.im| ^ 3) := by
  have he : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  apply ((cubic_summable h21).mul_right ((Real.sqrt x)⁻¹)).congr
  intro s
  rw [paperZero_re hRH s, he]
  unfold cubicWeight
  ring

#print axioms RHFrontier.ReciprocalMertens.cubic_le_square
#print axioms RHFrontier.ReciprocalMertens.cubic_weight_le
#print axioms RHFrontier.ReciprocalMertens.cubic_summable
#print axioms RHFrontier.ReciprocalMertens.cubic_mass_le
#print axioms RHFrontier.ReciprocalMertens.paperZero_re
#print axioms RHFrontier.ReciprocalMertens.J1_eq_mass_div_sqrt
#print axioms RHFrontier.ReciprocalMertens.J2_eq_mass_div_sqrt
#print axioms RHFrontier.ReciprocalMertens.J2_summable
end RHFrontier.ReciprocalMertens

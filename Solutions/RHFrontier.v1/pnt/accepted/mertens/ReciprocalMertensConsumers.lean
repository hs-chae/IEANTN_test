/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import ReciprocalMertens
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real IEANTN.SignedArithmetic

noncomputable def massRemainder (x : ℝ) : ℝ :=
  ((log x + 1) / (log x) ^ 2) * (0.04620999 / sqrt x) +
    ((log x + 4) / (log x) ^ 3) * (0.04620999 / sqrt x) + remainder x
noncomputable def thetaError (d x : ℝ) : ℝ :=
  sqrt x * log x * (log x - d) / (8 * π)
noncomputable def rawCurve (d x : ℝ) : ℝ :=
  thetaError d x / (x * log x) + massRemainder x
noncomputable def curve (d x : ℝ) : ℝ :=
  (log x - d) / (8 * π * sqrt x) + massRemainder x

/-- Exact Lee--Nosal2312.05628v4 Theorem1.2 theta component, PDF2.
This primary analytic theorem remains an explicit named source hypothesis. -/
def SourceLeeNosalTheta : Prop := RiemannHypothesis → ∀ x : ℝ, 2657 ≤ x →
  |Chebyshev.theta x - x| ≤ thetaError (log (log x)) x

theorem J1_summable (h21 : SourceBFKNW21) (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) :
    Summable (fun s : PaperZero =>
      (zeroMultiplicity s : ℝ) * x ^ (s.val.re - 1) / s.val.im ^ 2) := by
  have he : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  apply (h21.1.mul_right ((Real.sqrt x)⁻¹)).congr
  intro s
  rw [paperZero_re hRH s, he]
  unfold reciprocalWeight
  ring

theorem from_theta (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hRH : RiemannHypothesis) {x B : ℝ} (hx : 2 ≤ x)
    (hTheta : |Chebyshev.theta x - x| ≤ B) :
    |lambda x - log (log x) - mertensConstant| ≤
      B / (x * log x) + massRemainder x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hL : 0 < log x := log_pos (by linarith only [hx])
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hJ1 : J1 x ≤ 0.04620999 / sqrt x := by
    rw [J1_eq_mass_div_sqrt hRH hx0]
    exact div_le_div_of_nonneg_right h21.2 hs.le
  have hJ2 : J2 x ≤ 0.04620999 / sqrt x := by
    rw [J2_eq_mass_div_sqrt hRH hx0]
    exact div_le_div_of_nonneg_right ((cubic_mass_le h21).trans h21.2) hs.le
  have h1 := mul_le_mul_of_nonneg_left hJ1
    (show 0 ≤ (log x + 1) / (log x) ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hJ2
    (show 0 ≤ (log x + 4) / (log x) ^ 3 by positivity)
  have hT := div_le_div_of_nonneg_right hTheta
    (show 0 ≤ x * log x by positivity)
  have source := h15 x hx
  unfold massRemainder
  linarith only [source, h1, h2, hT]

theorem raw_curve_eq (d : ℝ) {x : ℝ} (hx : 1 < x) : rawCurve d x = curve d x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : sqrt x ≠ 0 := ne_of_gt (sqrt_pos.mpr hx0)
  have hL : log x ≠ 0 := ne_of_gt (log_pos hx)
  unfold rawCurve curve thetaError
  congr 1
  field_simp [hx0.ne', hs, hL, Real.pi_ne_zero]
  ring_nf
  rw [Real.sq_sqrt hx0.le]
  ring

theorem exact_gain (x : ℝ) :
    curve 2 x - curve (log (log x)) x = (log (log x) - 2) / (8 * π * sqrt x) := by
  unfold curve
  ring

theorem strict_gain {x : ℝ} (hx : 0 < x) (hL : 35 ≤ log x) :
    curve (log (log x)) x < curve 2 x := by
  have he : exp (2 : ℝ) = exp 1 * exp 1 := by
    convert exp_add (1 : ℝ) 1 using 1 <;> norm_num
  have he2 : exp (2 : ℝ) < 9 := by
    rw [he]
    nlinarith [exp_one_lt_three, exp_pos (1 : ℝ)]
  have hlog : 2 < log (log x) := by
    have h := log_lt_log (exp_pos (2 : ℝ)) (show exp (2 : ℝ) < log x by linarith)
    simpa using h
  have hpos : 0 < (log (log x) - 2) / (8 * π * sqrt x) :=
    div_pos (by linarith only [hlog]) (by positivity)
  rw [← exact_gain] at hpos
  linarith only [hpos]

/-- Actual reciprocal-prime sum with all Prop15 terms retained. The compared
old curve uses refined Schoenfeld L(L−2), not the weaker L² formula. -/
theorem actual_improved (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 2657 ≤ x) (hL : 35 ≤ log x) :
    |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x ∧
      curve (log (log x)) x < curve 2 x := by
  have hbase := from_theta h15 h21 hRH (by linarith only [hx]) (hLN hRH x hx)
  change |lambda x - log (log x) - mertensConstant| ≤ rawCurve (log (log x)) x at hbase
  rw [raw_curve_eq _ (by linarith only [hx])] at hbase
  exact ⟨hbase, strict_gain (by linarith only [hx]) hL⟩


#print axioms RHFrontier.ReciprocalMertens.J1_summable
#print axioms RHFrontier.ReciprocalMertens.from_theta
#print axioms RHFrontier.ReciprocalMertens.raw_curve_eq
#print axioms RHFrontier.ReciprocalMertens.exact_gain
#print axioms RHFrontier.ReciprocalMertens.strict_gain
#print axioms RHFrontier.ReciprocalMertens.actual_improved
end RHFrontier.ReciprocalMertens

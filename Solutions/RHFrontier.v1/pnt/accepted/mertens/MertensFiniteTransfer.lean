/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import ReciprocalMertensConsumers
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace RHFrontier.ReciprocalMertens.SafeFinite
open Real
/-- Exact new FiniteThetaSafe.v1 bounds interface, without importing its source
proof or any older false theta statement into the generic transfer. -/
def SafeThetaBounds : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (10 : ℝ)^19 →
  (60825 / 1000000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (1940785 / 1000000 : ℝ) * sqrt x
noncomputable def finiteCurve (x : ℝ) : ℝ :=
  (1940785 / 1000000 : ℝ) / (sqrt x * log x) + massRemainder x

theorem theta_abs (hTheta : SafeThetaBounds) {x : ℝ}
    (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |Chebyshev.theta x-x| ≤ (1940785 / 1000000 : ℝ) * sqrt x := by
  have h := hTheta x hx hX
  have hz : Chebyshev.theta x - x ≤ 0 := by
    have : 0 ≤ (60825 / 1000000 : ℝ) * sqrt x := by positivity
    linarith only [h.1, this]
  rw [abs_of_nonpos hz]
  linarith only [h.2]

theorem finite_curve_eq {x : ℝ} (hx : 1 < x) :
    (1940785 / 1000000 : ℝ) * sqrt x / (x * log x) + massRemainder x = finiteCurve x := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : sqrt x ≠ 0 := ne_of_gt (sqrt_pos.mpr hx0)
  have hL : log x ≠ 0 := ne_of_gt (log_pos hx)
  unfold finiteCurve
  congr 1
  field_simp [hx0.ne', hs, hL]
  ring_nf
  rw [Real.sq_sqrt hx0.le]

theorem actual_from_safe (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hTheta : SafeThetaBounds) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |lambda x-log (log x)-mertensConstant| ≤ finiteCurve x := by
  have h := from_theta h15 h21 hRH (by norm_num at hx ⊢; linarith only [hx])
    (theta_abs hTheta hx hX)
  rw [finite_curve_eq (by norm_num at hx ⊢; linarith only [hx])] at h
  exact h

theorem finite_onset_log {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) : 20 ≤ log x := by
  have he : exp (20 : ℝ) = (exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hp : (exp 1) ^ 20 ≤ (3 : ℝ) ^ 20 := by
    gcongr
    exact Real.exp_one_lt_three.le
  have hbound : exp (20 : ℝ) ≤ x := by
    rw [he]
    norm_num at hp hx ⊢
    linarith only [hp, hx]
  simpa using log_le_log (exp_pos (20 : ℝ)) hbound

theorem finite_strictly_below_global {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) :
    finiteCurve x < curve (log (log x)) x := by
  have hL := finite_onset_log hx
  have hx0 : 0 < x := by norm_num at hx; linarith only [hx]
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hL0 : 0 < log x := by linarith only [hL]
  have hd := Real.log_le_sub_one_of_pos (show 0 < log x / 2 by positivity)
  rw [Real.log_div hL0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hd
  have hl : log (log x) ≤ log x / 2 := by linarith [Real.log_two_lt_d9]
  have hp := mul_le_mul_of_nonneg_left
    (show log x / 2 ≤ log x - log (log x) by linarith only [hl]) hL0.le
  have hsq : 400 ≤ (log x) ^ 2 := by nlinarith only [hL]
  have hgap : 0 < log x * (log x - log (log x)) -
      (1940785 / 1000000 : ℝ) * 8 * π := by nlinarith [Real.pi_lt_d4]
  have hm := mul_pos hs hgap
  have ht : (1940785 / 1000000 : ℝ) / (sqrt x * log x) <
      (log x - log (log x)) / (8 * π * sqrt x) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < sqrt x * log x)
      (by positivity : 0 < 8 * π * sqrt x)).mpr
    nlinarith only [hm]
  unfold finiteCurve curve
  linarith only [ht]

#print axioms RHFrontier.ReciprocalMertens.SafeFinite.theta_abs
#print axioms RHFrontier.ReciprocalMertens.SafeFinite.finite_curve_eq
#print axioms RHFrontier.ReciprocalMertens.SafeFinite.actual_from_safe
#print axioms RHFrontier.ReciprocalMertens.SafeFinite.finite_onset_log
#print axioms RHFrontier.ReciprocalMertens.SafeFinite.finite_strictly_below_global
end RHFrontier.ReciprocalMertens.SafeFinite

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import MertensFinal
noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real
/-- A deliberately unoptimized clean corollary; the leading-factor comparison
uses the BFKNW zero-sum method, not solely the new Lee--Nosal theta secondary term. -/
theorem curve_below_unit {x : ℝ} (hx : 1 ≤ x) (hL : 256 ≤ log x) :
    curve (log (log x)) x < log x / (8 * π * sqrt x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hL0 : 0 < log x := by linarith only [hL]
  have ht := full_remainder_coarse hx (show 35 ≤ log x by linarith only [hL])
  have hlog := loglog_gt_three (show 35 ≤ log x by linarith only [hL])
  have hp := mul_lt_mul_of_pos_left hlog hL0
  have hgap : 0 < log x * log (log x) - 192 * π := by nlinarith [Real.pi_lt_d4]
  have hm := mul_pos hs hgap
  have hterm : 24 / (sqrt x * log x) < log (log x) / (8 * π * sqrt x) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < sqrt x * log x)
      (by positivity : 0 < 8 * π * sqrt x)).mpr
    nlinarith only [hm]
  have he : (log x - log (log x)) / (8 * π * sqrt x) +
      log (log x) / (8 * π * sqrt x) = log x / (8 * π * sqrt x) := by ring
  unfold curve
  linarith only [ht, hterm, he]

theorem actual_unit_bound (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : exp 256 ≤ x) :
    |lambda x - log (log x) - mertensConstant| < log x / (8 * π * sqrt x) := by
  have hx35 : exp 35 ≤ x := (exp_le_exp.mpr (by norm_num : (35 : ℝ) ≤ 256)).trans hx
  have hL : 256 ≤ log x := by simpa using log_le_log (exp_pos (256 : ℝ)) hx
  have h := (actual_full_portfolio h15 h21 hLN hRH hx35).1
  exact h.trans_lt (curve_below_unit (by linarith [(onset hx35).1]) hL)

#print axioms RHFrontier.ReciprocalMertens.curve_below_unit
#print axioms RHFrontier.ReciprocalMertens.actual_unit_bound
end RHFrontier.ReciprocalMertens

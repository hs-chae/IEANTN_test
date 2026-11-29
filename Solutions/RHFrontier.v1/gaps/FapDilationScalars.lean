/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LogNormDilationAffine
import FapTaylorScalars

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.DilationScalars
open RH080Next.Explicit RHFrontier.NormCoupling

def rationalCap : ℝ :=
  (507714 / 125000) / ((16 / 3) * (6283 / 2000) ^ 2) +
    (3909 / 5000) * (9809 / 10000) -
    (9 / 8) * (999999999 / 1000000000) * ((15561 / 10000) + 1) +
    (4 / 3) * (3927 / 1250) ^ 2 * (241 / 1000) * (9 / 16) ^ 3 *
      ((15565 / 10000) + 1 / 3) -
    (4 / 15) * (6283 / 2000) ^ 4 * (63 / 500) * (9 / 16) ^ 5 *
      ((15561 / 10000) + 1 / 5) +
    (8 / 315) * (3927 / 1250) ^ 6 * (11 / 100) * (9 / 16) ^ 7 *
      ((15565 / 10000) + 1 / 7)

theorem dilation_log_bounds :
    (613 / 625 : ℝ) ≤ log (8 / 3 : ℝ) ∧
      log (8 / 3 : ℝ) ≤ (9809 / 10000 : ℝ) ∧
      (15561 / 10000 : ℝ) ≤ -log (27 / 128 : ℝ) ∧
      -log (27 / 128 : ℝ) ≤ (15565 / 10000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_three_eighths_bounds
  have hinv : log (3 / 8 : ℝ) = -log (8 / 3 : ℝ) := by
    rw [show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, log_inv]
  have hτ : log (27 / 128 : ℝ) = 3 * log (3 / 8 : ℝ) + 2 * log 2 := by
    rw [show (27 / 128 : ℝ) = (3 / 8 : ℝ) ^ 3 * (2 : ℝ) ^ 2 by norm_num,
      log_mul (by norm_num : (3 / 8 : ℝ) ^ 3 ≠ 0) (by norm_num : (2 : ℝ) ^ 2 ≠ 0),
      log_pow, log_pow]
    norm_num
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem dilated_quartic_upper (F0 V μ2 μ4 A6 U : ℝ)
    (hF : (999999999 / 1000000000 : ℝ) ≤ F0)
    (hV : V ≤ (507714 / 125000 : ℝ)) (h2 : μ2 ≤ (241 / 1000 : ℝ))
    (h4 : (63 / 500 : ℝ) ≤ μ4) (h6 : A6 ≤ (11 / 100 : ℝ))
    (hU : U ≤ (3909 / 5000 : ℝ)) :
    dilatedQuarticUpper F0 V μ2 μ4 A6 U (8 / 3) (27 / 128) ≤
      -(241 / 200 : ℝ) := by
  obtain ⟨haLo, haHi, hτLo, hτHi⟩ := dilation_log_bounds
  let ell : ℝ := -log (27 / 128 : ℝ)
  have hellLo : (15561 / 10000 : ℝ) ≤ ell := hτLo
  have hellHi : ell ≤ (15565 / 10000 : ℝ) := hτHi
  have hell0 : 0 ≤ ell := by linarith only [hellLo]
  have hpilo : (6283 / 2000 : ℝ) ≤ π := by linarith [pi_gt_d4]
  have hpihi : π ≤ (3927 / 1250 : ℝ) := by linarith [pi_lt_d4]
  have hF0 : 0 ≤ F0 := by linarith only [hF]
  have hexpr : dilatedQuarticUpper F0 V μ2 μ4 A6 U (8 / 3) (27 / 128) =
      V / ((16 / 3 : ℝ) * π ^ 2) + U * log (8 / 3 : ℝ) -
        (9 / 8 : ℝ) * F0 * (ell + 1) +
        (4 / 3 : ℝ) * π ^ 2 * μ2 * (9 / 16 : ℝ) ^ 3 * (ell + 1 / 3) -
        (4 / 15 : ℝ) * π ^ 4 * μ4 * (9 / 16 : ℝ) ^ 5 * (ell + 1 / 5) +
        (8 / 315 : ℝ) * π ^ 6 * A6 * (9 / 16 : ℝ) ^ 7 * (ell + 1 / 7) := by
    dsimp [dilatedQuarticUpper, ell]
    ring
  have hden : (16 / 3 : ℝ) * (6283 / 2000 : ℝ) ^ 2 ≤ (16 / 3 : ℝ) * π ^ 2 := by
    gcongr
  have hVcap : V / ((16 / 3 : ℝ) * π ^ 2) ≤
      (507714 / 125000 : ℝ) / ((16 / 3) * (6283 / 2000) ^ 2) :=
    (div_le_div_of_nonneg_right hV (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
  have hUfirst := mul_le_mul_of_nonneg_right hU
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8 / 3))
  have hUlast := mul_le_mul_of_nonneg_left haHi
    (by norm_num : (0 : ℝ) ≤ 3909 / 5000)
  have hcenter : (9 / 8 : ℝ) * (999999999 / 1000000000) *
      ((15561 / 10000) + 1) ≤ (9 / 8 : ℝ) * F0 * (ell + 1) := by
    gcongr
  have h2first : (4 / 3 : ℝ) * π ^ 2 * μ2 * (9 / 16 : ℝ) ^ 3 * (ell + 1 / 3) ≤
      (4 / 3 : ℝ) * π ^ 2 * (241 / 1000) * (9 / 16 : ℝ) ^ 3 * (ell + 1 / 3) := by
    have h := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ (4 / 3 : ℝ) * π ^ 2 * (9 / 16 : ℝ) ^ 3 * (ell + 1 / 3))
    nlinarith
  have h2last : (4 / 3 : ℝ) * π ^ 2 * (241 / 1000) * (9 / 16 : ℝ) ^ 3 *
      (ell + 1 / 3) ≤
        (4 / 3 : ℝ) * (3927 / 1250) ^ 2 * (241 / 1000) * (9 / 16) ^ 3 *
          ((15565 / 10000) + 1 / 3) := by
    gcongr
  have h4last : (4 / 15 : ℝ) * (6283 / 2000) ^ 4 * (63 / 500) * (9 / 16) ^ 5 *
      ((15561 / 10000) + 1 / 5) ≤
        (4 / 15 : ℝ) * π ^ 4 * μ4 * (9 / 16) ^ 5 * (ell + 1 / 5) := by
    gcongr
  have h6first : (8 / 315 : ℝ) * π ^ 6 * A6 * (9 / 16 : ℝ) ^ 7 * (ell + 1 / 7) ≤
      (8 / 315 : ℝ) * π ^ 6 * (11 / 100) * (9 / 16 : ℝ) ^ 7 * (ell + 1 / 7) := by
    have h := mul_le_mul_of_nonneg_right h6
      (by positivity : 0 ≤ (8 / 315 : ℝ) * π ^ 6 * (9 / 16 : ℝ) ^ 7 * (ell + 1 / 7))
    nlinarith
  have h6last : (8 / 315 : ℝ) * π ^ 6 * (11 / 100) * (9 / 16 : ℝ) ^ 7 *
      (ell + 1 / 7) ≤
        (8 / 315 : ℝ) * (3927 / 1250) ^ 6 * (11 / 100) * (9 / 16) ^ 7 *
          ((15565 / 10000) + 1 / 7) := by
    gcongr
  have hnum : rationalCap ≤ -(241 / 200 : ℝ) := by norm_num [rationalCap]
  rw [hexpr]
  have htotal :
      V / ((16 / 3 : ℝ) * π ^ 2) + U * log (8 / 3 : ℝ) -
        (9 / 8 : ℝ) * F0 * (ell + 1) +
        (4 / 3 : ℝ) * π ^ 2 * μ2 * (9 / 16 : ℝ) ^ 3 * (ell + 1 / 3) -
        (4 / 15 : ℝ) * π ^ 4 * μ4 * (9 / 16 : ℝ) ^ 5 * (ell + 1 / 5) +
        (8 / 315 : ℝ) * π ^ 6 * A6 * (9 / 16 : ℝ) ^ 7 * (ell + 1 / 7) ≤
      rationalCap := by
    unfold rationalCap
    linarith
  exact htotal.trans hnum

end RHFrontier.DilationScalars

#print axioms RHFrontier.DilationScalars.dilation_log_bounds
#print axioms RHFrontier.DilationScalars.dilated_quartic_upper

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LogNormCoupling
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.NormCoupling
open RHFrontier.SignedLog RH080Next.Explicit RHFrontier.Moments

theorem intervalIntegrable_scaled_quartic_log (f0 mu2 mu4 a6 : ℝ) :
    IntervalIntegrable (fun u : ℝ => quarticLower f0 mu2 mu4 a6 (2 * u) * log u)
      volume 0 (1 / 4 : ℝ) := by
  convert intervalIntegrable_quartic_log f0 (4 * mu2) (16 * mu4) (64 * a6)
    (1 / 4 : ℝ) using 1
  funext u
  dsimp [quarticLower]
  ring

theorem integral_scaled_quartic_log_quarter (f0 mu2 mu4 a6 : ℝ) :
    4 * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), quarticLower f0 mu2 mu4 a6 (2 * u) * log u) =
      coupledTaylorUpper f0 0 mu2 mu4 a6 0 := by
  have hlog := intervalIntegral.intervalIntegrable_log' (a := 0) (b := (1 / 4 : ℝ))
  have h2 := (continuous_pow_succ_mul_log 1).intervalIntegrable (μ := volume) 0 (1 / 4 : ℝ)
  have h4 := (continuous_pow_succ_mul_log 3).intervalIntegrable (μ := volume) 0 (1 / 4 : ℝ)
  have h6 := (continuous_pow_succ_mul_log 5).intervalIntegrable (μ := volume) 0 (1 / 4 : ℝ)
  have heq : (fun u : ℝ => quarticLower f0 mu2 mu4 a6 (2 * u) * log u) =
      (fun u : ℝ => f0 * log u - (8 * π ^ 2 * mu2) * (u ^ 2 * log u) +
        ((32 / 3 : ℝ) * π ^ 4 * mu4) * (u ^ 4 * log u) -
          ((256 / 45 : ℝ) * π ^ 6 * a6) * (u ^ 6 * log u)) := by
    funext u
    dsimp [quarticLower]
    ring
  rw [heq, intervalIntegral.integral_sub
    (((hlog.const_mul f0).sub (h2.const_mul _)).add (h4.const_mul _))
    (h6.const_mul _)]
  rw [intervalIntegral.integral_add ((hlog.const_mul f0).sub (h2.const_mul _))
    (h4.const_mul _)]
  rw [intervalIntegral.integral_sub (hlog.const_mul f0) (h2.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  have hi2 := RHFrontier.SignedLog.integral_pow_succ_mul_log_from_zero 1
    (1 / 4 : ℝ) (by norm_num)
  have hi4 := RHFrontier.SignedLog.integral_pow_succ_mul_log_from_zero 3
    (1 / 4 : ℝ) (by norm_num)
  have hi6 := RHFrontier.SignedLog.integral_pow_succ_mul_log_from_zero 5
    (1 / 4 : ℝ) (by norm_num)
  norm_num only [Nat.reduceAdd] at hi2 hi4 hi6
  rw [hi2, hi4, hi6, integral_log]
  have hquarter : log (1 / 4 : ℝ) = -2 * log 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow,
      Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [log_one, zero_sub]
    ring
  rw [hquarter]
  simp only [zero_mul, sub_zero, add_zero]
  dsimp [coupledTaylorUpper]
  ring

/-- The original computed total norm strengthens the signed-log estimate;
all remaining quantities are the same actual continuous affine moments. -/
theorem signed_log_affine_coupled_le (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length - 1) = 0) (U : ℝ)
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤
      coupledTaylorUpper (nodalF0 nodes m) (nodalV1 nodes m)
        (∫ v : ℝ, v ^ 2 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 4 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 6 * |affineSpectrum nodes m v|) U := by
  let W := affineSpectrum nodes m
  let F := inverseCosine W
  let mu2 := ∫ v : ℝ, v ^ 2 * W v
  let mu4 := ∫ v : ℝ, v ^ 4 * W v
  let a6 := ∫ v : ℝ, v ^ 6 * |W v|
  have hi := integrable_affineSpectrum nodes m hlen hm
  have lower (u : ℝ) : quarticLower (nodalF0 nodes m) mu2 mu4 a6 u ≤ F u := by
    have h := RHFrontier.Taylor.integral_cos_quartic_lower W u hi
      (integrable_pow_mul_affineSpectrum 2 nodes m hm)
      (integrable_pow_mul_affineSpectrum 4 nodes m hm)
      (integrable_six_abs_affineSpectrum nodes m hm)
    rw [integral_affineSpectrum nodes m hm] at h
    exact h
  have tail (u : ℝ) (hu : 1 < u) : |F u| ≤ (nodalV1 nodes m / (4 * π ^ 2)) / u ^ 2 := by
    have h := inverseCosine_affineSpectrum_variation_bound nodes m hlen hm hlast u
      (by linarith only [hu])
    convert h using 1
    field_simp
  have bound := signed_log_coupled_of_lower F
    (quarticLower (nodalF0 nodes m) mu2 mu4 a6) U (nodalV1 nodes m / (4 * π ^ 2))
    (continuous_inverseCosine W hi) (inverseCosine_even W)
    (integrable_inverseCosine_affineSpectrum nodes m hlen hm hlast) hNorm
    (intervalIntegrable_scaled_quartic_log _ _ _ _) (fun u _ => lower u) tail
  rw [integral_scaled_quartic_log_quarter] at bound
  dsimp [F, W, mu2, mu4, a6] at bound
  convert bound using 1 <;> dsimp [coupledTaylorUpper] <;> ring

end RHFrontier.NormCoupling

#print axioms RHFrontier.NormCoupling.intervalIntegrable_scaled_quartic_log
#print axioms RHFrontier.NormCoupling.integral_scaled_quartic_log_quarter
#print axioms RHFrontier.NormCoupling.signed_log_affine_coupled_le

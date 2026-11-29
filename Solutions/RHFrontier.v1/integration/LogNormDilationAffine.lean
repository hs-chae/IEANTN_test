/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LogNormDilation
import LogNormCouplingAffine

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.NormCoupling
open RHFrontier.SignedLog RH080Next.Explicit RHFrontier.Moments

def dilatedQuarticUpper (f0 V mu2 mu4 a6 U a τ : ℝ) : ℝ :=
  V / (2 * a * π ^ 2) + U * log a +
    2 * (a * τ) * f0 * (log τ - 1) -
    (4 / 3 : ℝ) * π ^ 2 * mu2 * (a * τ) ^ 3 * (log τ - 1 / 3) +
    (4 / 15 : ℝ) * π ^ 4 * mu4 * (a * τ) ^ 5 * (log τ - 1 / 5) -
    (8 / 315 : ℝ) * π ^ 6 * a6 * (a * τ) ^ 7 * (log τ - 1 / 7)

theorem intervalIntegrable_dilated_quartic_log (f0 mu2 mu4 a6 a τ : ℝ) :
    IntervalIntegrable (fun u : ℝ => quarticLower f0 mu2 mu4 a6 (a * u) * log u)
      volume 0 τ := by
  convert intervalIntegrable_quartic_log f0 (a ^ 2 * mu2) (a ^ 4 * mu4)
    (a ^ 6 * a6) τ using 1
  funext u
  dsimp [quarticLower]
  ring

theorem integral_dilated_quartic_log (f0 mu2 mu4 a6 a τ : ℝ) (hτ : 0 < τ) :
    2 * a * (∫ u in (0 : ℝ)..τ, quarticLower f0 mu2 mu4 a6 (a * u) * log u) =
      dilatedQuarticUpper f0 0 mu2 mu4 a6 0 a τ := by
  have hlog := intervalIntegral.intervalIntegrable_log' (a := 0) (b := τ)
  have h2 := (continuous_pow_succ_mul_log 1).intervalIntegrable (μ := volume) 0 τ
  have h4 := (continuous_pow_succ_mul_log 3).intervalIntegrable (μ := volume) 0 τ
  have h6 := (continuous_pow_succ_mul_log 5).intervalIntegrable (μ := volume) 0 τ
  have heq : (fun u : ℝ => quarticLower f0 mu2 mu4 a6 (a * u) * log u) =
      (fun u : ℝ => f0 * log u - (2 * π ^ 2 * mu2 * a ^ 2) * (u ^ 2 * log u) +
        ((2 / 3 : ℝ) * π ^ 4 * mu4 * a ^ 4) * (u ^ 4 * log u) -
          ((4 / 45 : ℝ) * π ^ 6 * a6 * a ^ 6) * (u ^ 6 * log u)) := by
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
  have hi2 := integral_pow_succ_mul_log_from_zero 1 τ hτ
  have hi4 := integral_pow_succ_mul_log_from_zero 3 τ hτ
  have hi6 := integral_pow_succ_mul_log_from_zero 5 τ hτ
  norm_num only [Nat.reduceAdd] at hi2 hi4 hi6
  rw [hi2, hi4, hi6, integral_log]
  simp only [zero_mul, sub_zero, add_zero]
  dsimp [dilatedQuarticUpper]
  ring

theorem signed_log_affine_dilated_le (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length - 1) = 0) (U a τ : ℝ)
    (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤
      dilatedQuarticUpper (nodalF0 nodes m) (nodalV1 nodes m)
        (∫ v : ℝ, v ^ 2 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 4 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 6 * |affineSpectrum nodes m v|) U a τ := by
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
  have bound := signed_log_coupled_of_lower_dilation F
    (quarticLower (nodalF0 nodes m) mu2 mu4 a6) U (nodalV1 nodes m / (4 * π ^ 2)) a τ
    ha hτ hτ1 (continuous_inverseCosine W hi) (inverseCosine_even W)
    (integrable_inverseCosine_affineSpectrum nodes m hlen hm hlast) hNorm
    (intervalIntegrable_dilated_quartic_log _ _ _ _ _ _) (fun u _ => lower u) tail
  rw [integral_dilated_quartic_log _ _ _ _ _ _ hτ] at bound
  dsimp [F, W, mu2, mu4, a6] at bound
  convert bound using 1 <;> dsimp [dilatedQuarticUpper] <;> ring

end RHFrontier.NormCoupling

#print axioms RHFrontier.NormCoupling.intervalIntegrable_dilated_quartic_log
#print axioms RHFrontier.NormCoupling.integral_dilated_quartic_log
#print axioms RHFrontier.NormCoupling.signed_log_affine_dilated_le

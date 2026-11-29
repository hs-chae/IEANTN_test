/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13FapSlabs
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real Set MeasureTheory
open RH080Next.Explicit RHFrontier.Exposure.Primitives RHFrontier.Moments
open RHFrontier.SignedLog RHFrontier.FapMomentPV RHFrontier.Taylor
namespace FixedFap
abbrev tau : ℝ := 145/256
abbrev P0 : ℝ := 999999999/1000000000
abbrev B2 : ℝ := 47566/10000
abbrev B4 : ℝ := 8185/1000
abbrev B6 : ℝ := 9373/1000
def poly (u : ℝ) : ℝ := P0-B2*u^2+B4*u^4-B6*u^6

theorem poly_lower (h : OldFapScalars) (u : ℝ) :
    poly u ≤ inverseCosine (affineSpectrum fapNodes 80) u := by
  let W := affineSpectrum fapNodes 80
  let f0 := nodalF0 fapNodes 80
  let m2 := ∫ v : ℝ, v^2*W v
  let m4 := ∫ v : ℝ, v^4*W v
  let a6 := ∫ v : ℝ, v^6*|W v|
  have hl : 2 ≤ fapNodes.length := by rw [len]; decide
  have hz : node fapNodes (fapNodes.length-1) = 0 := by rw [len]; exact last
  have hm : 0 < (80:ℕ) := by decide
  obtain ⟨q2, q4, q6⟩ := source_output_qspec _ _ _ actual_source_main_result
  have a2 : ((qFullMoment 2 fapNodes 80 : ℚ) : ℝ) ≤ 24097054823626/100000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr q2
  have a4 : (12606933720564/100000000000000:ℝ) ≤ (qFullMoment 4 fapNodes 80 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr q4
  have a6' : ((qAbsoluteMomentUpper 6 fapNodes 80 : ℚ) : ℝ) ≤ 10967102019662/100000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr q6
  have e2 : m2 ≤ (24097054823626/100000000000000:ℝ) :=
    (integral_sq_affineSpectrum_eq_qFullMoment fapNodes 80 hl hm hz).trans_le a2
  have e4 : (12606933720564/100000000000000:ℝ) ≤ m4 :=
    a4.trans_eq (integral_four_affineSpectrum_eq_qFullMoment fapNodes 80 hl hm hz).symm
  have e6 : a6 ≤ (10967102019662/100000000000000:ℝ) :=
    (integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper fapNodes 80 hl hm hz).trans a6'
  have plo : (6283/2000:ℝ) ≤ π := by linarith [pi_gt_d4]
  have phi : π ≤ (3927/1250:ℝ) := by linarith [pi_lt_d4]
  have v2 : 2*π^2*m2 ≤ B2 := by
    calc
      _ ≤ 2*π^2*(24097054823626/100000000000000:ℝ) := by gcongr
      _ ≤ 2*(3927/1250:ℝ)^2*(24097054823626/100000000000000) := by gcongr
      _ ≤ _ := by norm_num [B2]
  have v4 : B4 ≤ (2/3:ℝ)*π^4*m4 := by
    calc
      _ ≤ (2/3:ℝ)*(6283/2000)^4*(12606933720564/100000000000000) := by norm_num [B4]
      _ ≤ _ := by gcongr
  have v6 : (4/45:ℝ)*π^6*a6 ≤ B6 := by
    calc
      _ ≤ (4/45:ℝ)*π^6*(10967102019662/100000000000000) := by gcongr
      _ ≤ (4/45:ℝ)*(3927/1250)^6*(10967102019662/100000000000000) := by gcongr
      _ ≤ _ := by norm_num [B6]
  have hh := integral_cos_quartic_lower W u (integrable_affineSpectrum fapNodes 80 hl hm)
      (integrable_pow_mul_affineSpectrum 2 fapNodes 80 hm)
      (integrable_pow_mul_affineSpectrum 4 fapNodes 80 hm)
      (integrable_six_abs_affineSpectrum fapNodes 80 hm)
  rw [show (∫ v : ℝ, W v) = f0 from integral_affineSpectrum fapNodes 80 hm] at hh
  change quarticLower f0 m2 m4 a6 u ≤ _ at hh
  apply le_trans _ hh
  unfold poly quarticLower
  have h2 := mul_le_mul_of_nonneg_right v2 (sq_nonneg u)
  have h4 := mul_le_mul_of_nonneg_right v4 (by positivity : 0 ≤ u^4)
  have h6 := mul_le_mul_of_nonneg_right v6 (by positivity : 0 ≤ u^6)
  have hf : P0 ≤ f0 := h.1
  linear_combination h2 + h4 + h6 + hf

theorem center_polynomial : 2*(∫ u in (0:ℝ)..tau, poly u*log u) ≤ -(1368/1000:ℝ) := by
  have hτ : 0 < tau := by norm_num
  have hi := intervalIntegral.intervalIntegrable_log' (a := 0) (b := tau)
  have h2 := (continuous_pow_succ_mul_log 1).intervalIntegrable (μ := volume) 0 tau
  have h4 := (continuous_pow_succ_mul_log 3).intervalIntegrable (μ := volume) 0 tau
  have h6 := (continuous_pow_succ_mul_log 5).intervalIntegrable (μ := volume) 0 tau
  have he : (fun u : ℝ => poly u*log u) =
      (fun u : ℝ => P0*log u - B2*(u^2*log u) + B4*(u^4*log u) - B6*(u^6*log u)) := by
    funext u; unfold poly; ring
  rw [he, intervalIntegral.integral_sub (((hi.const_mul P0).sub (h2.const_mul B2)).add (h4.const_mul B4))
    (h6.const_mul B6),
    intervalIntegral.integral_add ((hi.const_mul P0).sub (h2.const_mul B2)) (h4.const_mul B4),
    intervalIntegral.integral_sub (hi.const_mul P0) (h2.const_mul B2)]
  simp only [intervalIntegral.integral_const_mul]
  have e2 := integral_pow_succ_mul_log_from_zero 1 tau hτ
  have e4 := integral_pow_succ_mul_log_from_zero 3 tau hτ
  have e6 := integral_pow_succ_mul_log_from_zero 5 tau hτ
  norm_num only [Nat.reduceAdd] at e2 e4 e6
  rw [e2,e4,e6,integral_log]
  have hL := log_lb 0 (1421/2500) (256/145) 12 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ])
  rw [show (256/145:ℝ) = tau⁻¹ by norm_num [tau], log_inv] at hL
  norm_num [P0,B2,B4,B6,tau] at hL ⊢
  linarith only [hL]

theorem central_log (h : OldFapScalars) :
    2*(∫ u in (0:ℝ)..tau, |inverseCosine (affineSpectrum fapNodes 80) u| * log u) ≤ -(1368/1000:ℝ) := by
  let F := inverseCosine (affineSpectrum fapNodes 80)
  have hF : Continuous F := continuous_inverseCosine _
    (integrable_affineSpectrum fapNodes 80 (by rw [len]; decide) (by decide))
  have hP : Continuous poly := by unfold poly; fun_prop
  have hi := intervalIntegral.intervalIntegrable_log' (a := 0) (b := tau)
  have hiF : IntervalIntegrable (fun u => |F u| * log u) volume 0 tau := by
    simpa only [mul_comm] using hi.mul_continuousOn hF.abs.continuousOn
  have hiP : IntervalIntegrable (fun u => poly u*log u) volume 0 tau := by
    simpa only [mul_comm] using hi.mul_continuousOn hP.continuousOn
  have hb := intervalIntegral.integral_mono_on (by norm_num : 0 ≤ tau) hiF hiP
    (fun u hu => mul_le_mul_of_nonpos_right ((poly_lower h u).trans (le_abs_self _))
      (log_nonpos hu.1 (hu.2.trans (by norm_num))))
  linarith only [hb,center_polynomial]

#print axioms poly_lower
#print axioms central_log
end FixedFap

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex), derived from the independently checked D13 proof
-/
import D13Weighted
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real Set MeasureTheory FixedFap
open RH080Next.Explicit RHFrontier.Exposure.Primitives
namespace RHFrontier.D13NormProvider

/-- Same localized signed-log proof and exact budget, with the total norm
as an explicit, genuinely used numerical input. The live C FFT samples enter
through D13Mass; the original selected D13 source is preserved separately. -/
theorem signed_of_norm (h : OldFapScalars)
    (hU : (∫ u : ℝ, |F u|) ≤ U) :
    (∫ u : ℝ, |F u| * log |u|) ≤ -(13648/10000:ℝ) := by
  let g : ℝ → ℝ := fun u => |F u| * log u
  let w : ℝ → ℝ := fun u => |F u|
  let v : ℝ := 103/1000
  have hV := h.2.2.2.1
  have htail (u : ℝ) (hu : 1 < u) : |F u| ≤ v/u^2 := by
    have hg := inverseCosine_affineSpectrum_variation_bound fapNodes 80 (by rw [len]; decide)
      (by decide) (by rw [len]; exact last) u (by linarith)
    have hpi : (6283/2000:ℝ) ≤ π := by linarith [pi_gt_d4]
    have hden : 4*(6283/2000:ℝ)^2 ≤ 4*π^2 := by nlinarith [pi_pos]
    have hv : nodalV1 fapNodes 80 ≤ v*(4*π^2) := by
      have hmul := mul_le_mul_of_nonneg_left hden (show 0 ≤ v by positivity)
      exact hV.trans ((by norm_num [v] : (507714/125000:ℝ) ≤ v*(4*(6283/2000)^2)).trans hmul)
    refine hg.trans ?_
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (div_le_iff₀ (by positivity)).mpr hv
  have S := central_log h
  have hC := weight_sum 204 (by decide) (by decide)
  norm_num [meshStep] at hC
  have hM := mass_from_quadrature 0 58 (by decide) (by decide)
  norm_num [meshStep,tau] at hM
  have hm : Integrable w := integF
  have hg : IntegrableOn g (Ioi 0) := integrableOn_signed_log_of_continuous_tail F contF v htail
  have hf : Function.Even F := inverseCosine_even _
  have hf' (u : ℝ) : |F (|u|)| = |F u| := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg (lt_of_not_ge hu),hf u]
  have hnorm : (∫ u : ℝ, w u) = 2*(∫ u in Ioi (0:ℝ), w u) := by
    have ee : (fun u : ℝ => w u) = (fun u => w |u|) := by funext u; exact (hf' u).symm
    conv_lhs => rw [ee,integral_comp_abs]
  change (∫ u : ℝ, w u) ≤ U at hU
  rw [hnorm] at hU
  have hlog : (∫ u : ℝ, |F u| * log |u|) = 2*(∫ u in Ioi (0:ℝ), g u) := by
    have ee : (fun u : ℝ => |F u| * log |u|) = (fun u => g |u|) := by
      funext u; unfold g; rw [hf']
    rw [ee,integral_comp_abs]
  have hτ : 0 < tau := by norm_num
  have hτs : tau ≤ stop := by norm_num
  have hsa : stop ≤ (128:ℝ) := by norm_num
  have hsp : 0 < stop := by norm_num
  have g0 := split_Ioi_at g 0 tau hτ.le hg
  have g1 := split_Ioi_at g tau stop hτs (hg.mono_set (Ioi_subset_Ioi hτ.le))
  have g2 := split_Ioi_at g stop 128 hsa (hg.mono_set (Ioi_subset_Ioi hsp.le))
  have w0 := split_Ioi_at w 0 tau hτ.le hm.integrableOn
  have w1 := split_Ioi_at w tau stop hτs hm.integrableOn
  have w2 := split_Ioi_at w stop 128 hsa hm.integrableOn
  have hG : IntervalIntegrable g volume tau stop :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτs).mpr (hg.mono_set (fun u hu => hτ.trans hu.1))
  have hW : IntervalIntegrable (fun u => L*w u) volume tau stop :=
    (hm.const_mul L).intervalIntegrable
  change (∫ u in tau..stop, g u-L*w u) ≤ _ at hC
  rw [intervalIntegral.integral_sub hG hW, intervalIntegral.integral_const_mul] at hC
  have hϕ := log_128_le_L
  have g3 := interval_log_upper F stop 128 128 hsp hsa le_rfl contF
  have w3 : 0 ≤ ∫ u in stop..(128:ℝ), w u := intervalIntegral.integral_nonneg hsa (fun u hu => abs_nonneg _)
  have g3' := g3.trans (mul_le_mul_of_nonneg_right hϕ w3)
  have g4 := shift_tail_upper F 128 v (by norm_num) (by positivity) contF integF htail
  have w4 : 0 ≤ ∫ u in Ioi (128:ℝ), w u := integral_nonneg (fun u => abs_nonneg _)
  have g4' := g4.trans (add_le_add_left (mul_le_mul_of_nonneg_right hϕ w4) _)
  change (∫ u in stop..(128:ℝ), g u) ≤ L*(∫ u in stop..(128:ℝ), w u) at g3'
  change (∫ u in Ioi (128:ℝ), g u) ≤ L*(∫ u in Ioi (128:ℝ), w u)+v/128 at g4'
  change 2*(∫ u in (0:ℝ)..tau, g u) ≤ -(1368/1000:ℝ) at S
  change (massQ 0 58:ℝ) ≤ ∫ u in (0:ℝ)..tau, w u at hM
  have wU := mul_le_mul_of_nonneg_left hU (by norm_num : 0 ≤ L)
  have wM := mul_le_mul_of_nonneg_left hM (by norm_num : 0 ≤ L)
  have w0' := congrArg (fun z : ℝ => L*z) w0
  have w1' := congrArg (fun z : ℝ => L*z) w1
  have w2' := congrArg (fun z : ℝ => L*z) w2
  have htotal : (∫ u : ℝ, |F u| * log |u|) ≤ (qBudget:ℝ) := by
    rw [hlog]
    unfold qBudget
    push_cast
    linear_combination S + 2*hC + 2*g3' + 2*g4' + 2*g0 + 2*g1 + 2*g2 +
      wU + 2*wM - 2*w0' - 2*w1' - 2*w2'
  have hq : qBudget ≤ -(13648/10000:ℚ) := by decide +kernel
  exact htotal.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hq)


#print axioms RHFrontier.D13NormProvider.signed_of_norm
end RHFrontier.D13NormProvider

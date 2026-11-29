/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13Mass
import D13Center
import D13LocalizedLog
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real Set MeasureTheory
open RH080Next.Explicit RHFrontier.Exposure.Primitives
namespace FixedFap

def ellQ (x : ℚ) : ℚ :=
  min (-(47000/100000)+x/(5/8)-1) (min (-(28768/100000)+x/(3/4)-1) (min (-(10536/100000)+x/(9/10)-1) (min (0+x/(1)-1) (min (22315/100000+x/(5/4)-1) (min (40547/100000+x/(3/2)-1) (min (55962/100000+x/(7/4)-1) (69315/100000+x/(2)-1)))))))

def ell (x : ℝ) : ℝ :=
  min (-(47000/100000)+x/(5/8)-1) (min (-(28768/100000)+x/(3/4)-1) (min (-(10536/100000)+x/(9/10)-1) (min (0+x/(1)-1) (min (22315/100000+x/(5/4)-1) (min (40547/100000+x/(3/2)-1) (min (55962/100000+x/(7/4)-1) (69315/100000+x/(2)-1)))))))

theorem cast_ellQ (x : ℚ) : (ellQ x : ℝ) = ell (x:ℝ) := by
  unfold ellQ ell
  push_cast
  norm_num

theorem log_tangent_upper (x z L : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hL : log z ≤ L) : log x ≤ L+x/z-1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hz)
  rw [log_div hx.ne' hz.ne'] at h
  linarith

theorem log_le_exp_sum (x L : ℝ) (hx : 0 < x) (hL : 0 ≤ L) (n : ℕ)
    (h : x ≤ ∑ i ∈ Finset.range n, L^i/(i.factorial:ℝ)) : log x ≤ L :=
  (log_le_iff_le_exp hx).mpr (h.trans (sum_le_exp_of_nonneg hL n))

theorem log_le_ell (x : ℝ) (hx : 0 < x) : log x ≤ ell x := by
  unfold ell
  repeat' apply le_min
  · apply log_tangent_upper x (5/8) (-(47000/100000)) hx (by norm_num)
    have h := log_lb 0 (-(-(47000/100000))) (8/5) 12 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    rw [show (8/5:ℝ) = (5/8:ℝ)⁻¹ by norm_num,log_inv] at h
    norm_num at h ⊢
    linarith only [h]
  · apply log_tangent_upper x (3/4) (-(28768/100000)) hx (by norm_num)
    have h := log_lb 0 (-(-(28768/100000))) (4/3) 12 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    rw [show (4/3:ℝ) = (3/4:ℝ)⁻¹ by norm_num,log_inv] at h
    norm_num at h ⊢
    linarith only [h]
  · apply log_tangent_upper x (9/10) (-(10536/100000)) hx (by norm_num)
    have h := log_lb 0 (-(-(10536/100000))) (10/9) 12 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    rw [show (10/9:ℝ) = (9/10:ℝ)⁻¹ by norm_num,log_inv] at h
    norm_num at h ⊢
    linarith only [h]
  · apply log_tangent_upper x (1) (0) hx (by norm_num)
    norm_num
  · apply log_tangent_upper x (5/4) (22315/100000) hx (by norm_num)
    exact log_le_exp_sum (5/4) (22315/100000) (by norm_num) (by norm_num) 12
      (by norm_num [Finset.sum_range_succ])
  · apply log_tangent_upper x (3/2) (40547/100000) hx (by norm_num)
    exact log_le_exp_sum (3/2) (40547/100000) (by norm_num) (by norm_num) 12
      (by norm_num [Finset.sum_range_succ])
  · apply log_tangent_upper x (7/4) (55962/100000) hx (by norm_num)
    exact log_le_exp_sum (7/4) (55962/100000) (by norm_num) (by norm_num) 12
      (by norm_num [Finset.sum_range_succ])
  · apply log_tangent_upper x (2) (69315/100000) hx (by norm_num)
    exact log_le_exp_sum (2) (69315/100000) (by norm_num) (by norm_num) 12
      (by norm_num [Finset.sum_range_succ])

abbrev LQ : ℚ := 4852031/1000000
abbrev L : ℝ := 4852031/1000000
abbrev stop : ℝ := 255/128

theorem ell_le_L (x : ℝ) (hx : x ≤ 2) : ell x ≤ L := by
  unfold ell
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_left _ _)
  norm_num [L]
  linarith

theorem log_128_le_L : log (128:ℝ) ≤ L := by
  rw [show (128:ℝ) = 2^7 by norm_num, log_pow]
  norm_num [L]
  linarith [log_two_lt_d9]

def weightQ (i : ℕ) : ℚ :=
    (ellQ ((5/512)*(i+1)) - LQ) * max 0 (massQ i (i+1))

def qBudget : ℚ :=
    -(1368/1000) + LQ*((7817960157900848:ℚ)/10000000000000000-2*massQ 0 58) +
      2*(∑ i ∈ Finset.Ico 58 204, weightQ i) + 2*(103/1000)/128

def gShift (u : ℝ) : ℝ := |F u| * log u - L*|F u|

theorem gShift_on (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable gShift volume a b := by
  have hc : ContinuousOn (fun u : ℝ => |F u| * log u) (uIcc a b) :=
    contF.abs.continuousOn.mul (continuousOn_log.mono (by
      rw [uIcc_of_le hab]
      intro u hu
      exact (ha.trans_le hu.1).ne'))
  exact hc.intervalIntegrable.sub ((contF.abs.const_mul L).intervalIntegrable _ _)

theorem weight_cell (i : ℕ) (hi : 58 ≤ i) (hi2 : i+1 ≤ 204) :
    (∫ u in (meshStep*(i:ℝ))..(meshStep*((i+1:ℕ):ℝ)), gShift u) ≤ (weightQ i:ℝ) := by
  let a : ℝ := meshStep*i
  let b : ℝ := meshStep*((i+1:ℕ):ℝ)
  have ha : 0 < a := by
    have h : 0 < i := by omega
    dsimp [a]
    positivity
  have hb : b ≤ 2 := by
    have h : (((i+1:ℕ):ℝ)) ≤ 204 := by exact_mod_cast hi2
    dsimp [b]; norm_num [meshStep] at h ⊢; linarith
  have hab : a ≤ b := by dsimp [a,b]; gcongr; omega
  have hbb : 0 < b := ha.trans_le hab
  have hint := interval_log_upper F a b b ha hab le_rfl contF
  have hFi : IntervalIntegrable (fun u : ℝ => |F u|) volume a b := contF.abs.intervalIntegrable _ _
  have hlog : IntervalIntegrable (fun u : ℝ => |F u| * log u) volume a b :=
    (show ContinuousOn (fun u : ℝ => |F u| * log u) (uIcc a b) from
      contF.abs.continuousOn.mul (continuousOn_log.mono (by
        rw [uIcc_of_le hab]
        intro u hu
        exact (ha.trans_le hu.1).ne'))).intervalIntegrable
  have hF0 : 0 ≤ ∫ u in a..b, |F u| :=
    intervalIntegral.integral_nonneg hab (fun u hu => abs_nonneg _)
  have hM := mass_from_quadrature i (i+1) (by omega) hi2
  change (massQ i (i+1):ℝ) ≤ ∫ u in a..b, |F u| at hM
  have hM' := max_le hF0 hM
  have hnum := mul_le_mul_of_nonneg_right (log_le_ell b hbb) hF0
  have hneg : ell b - L ≤ 0 := sub_nonpos.mpr (ell_le_L b hb)
  have hmul := mul_le_mul_of_nonpos_left hM' hneg
  have he : (weightQ i : ℝ) = (ell b-L)*max 0 (massQ i (i+1):ℝ) := by
    unfold weightQ
    push_cast
    rw [cast_ellQ]
    norm_num [b,meshStep,L,LQ]
  change _ ≤ (weightQ i : ℝ)
  unfold gShift
  rw [intervalIntegral.integral_sub hlog (hFi.const_mul _),
    intervalIntegral.integral_const_mul, he]
  linear_combination hint + hnum + hmul

theorem weight_sum (n : ℕ) (hn : 58 ≤ n) (hn2 : n ≤ 204) :
    (∫ u in tau..(meshStep*(n:ℝ)), gShift u) ≤ ((∑ i ∈ Finset.Ico 58 n, weightQ i : ℚ):ℝ) := by
  have htau : tau = meshStep*(58:ℝ) := by norm_num [tau,meshStep]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n < 58
    · have hc : n+1 = 58 := by omega
      rw [hc]
      norm_num [htau]
    have hn' : 58 ≤ n := by omega
    have hpos : 0 < meshStep*(n:ℝ) := by
      have hh : 0 < n := by omega
      positivity
    have hle : tau ≤ meshStep*(n:ℝ) := by
      have hr : (58:ℝ) ≤ n := by exact_mod_cast hn'
      rw [htau]; gcongr
    have hle' : meshStep*(n:ℝ) ≤ meshStep*((n+1:ℕ):ℝ) := by gcongr; omega
    rw [Finset.sum_Ico_succ_top hn', Rat.cast_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals (gShift_on _ _ (by norm_num) hle)
      (gShift_on _ _ hpos hle')]
    exact add_le_add (ih hn' (by omega)) (weight_cell n hn' hn2)

theorem signed_weighted (h : OldFapScalars) (hBR : SourceBRFourierNormFive) :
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
  have hU := original_fap_norm hBR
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

#print axioms signed_weighted
end FixedFap

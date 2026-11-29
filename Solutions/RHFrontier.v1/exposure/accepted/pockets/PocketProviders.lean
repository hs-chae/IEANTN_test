/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FrontierPrimitivePack
import PopulationAffineFacts
import FapMomentRational

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

noncomputable section
open Real Set MeasureTheory Filter
open RH080Next.Explicit IEANTN.CMSFunctional
open RHFrontier.Exposure.Primitives
namespace CubeCollars

structure AnalyticInputs : Prop where
  rh : RiemannHypothesis
  strip : SourceBRFourierNormStrip
  brnorm : SourceBRFourierNormFive
  gw : SourceCMSGuinandWeil
  digamma : SourceDLMFDigammaIntegral
  zero : SourceCMSZeroPartialSummationProofScheme
  zeroCount : SourceCMSZeroCounting
  eta : SourceDLMFRealEtaIntegral
  mv : SourceMontgomeryVaughan

abbrev pop := RHFrontier.Population.Data.affineNodes

def qH (a : List ℚ) (m : ℕ) : ℚ :=
  max 0 (a.getD m 0) + ∑ j ∈ Finset.Ico m (a.length - 1),
    max 0 (max 0 (a.getD (j+1) 0) - max 0 (a.getD j 0))
def qMu (a : List ℚ) (m : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (a.length - 1),
    ((6 * (j : ℚ)^2 + 4*j + 1) * |a.getD j 0| +
      (6 * (j : ℚ)^2 + 8*j + 3) * |a.getD (j+1) 0|)) / (6 * (m : ℚ)^3)

theorem qH_cast (a : List ℚ) (m : ℕ) : (qH a m : ℝ) = nodalH a m := by
  unfold qH nodalH node
  push_cast
  rfl

theorem qMu_cast (a : List ℚ) (m : ℕ) : (qMu a m : ℝ) = nodalMu2Upper a m := by
  unfold qMu nodalMu2Upper node
  push_cast
  rfl

theorem pop_H : nodalH pop 80 ≤ (222/1000 : ℝ) := by
  rw [← qH_cast]
  have h := (Rat.cast_le (K := ℝ)).mpr (show qH pop 80 ≤ (222/1000 : ℚ) by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h.trans (by norm_num)

theorem pop_Mu : nodalMu2Upper pop 80 ≤ (545/1000 : ℝ) := by
  rw [← qMu_cast]
  have h := (Rat.cast_le (K := ℝ)).mpr (show qMu pop 80 ≤ (545/1000 : ℚ) by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h.trans (by norm_num)

theorem pop_V : nodalV1 pop 80 ≤ (17903/1000 : ℝ) := by
  rw [← RHFrontier.Population.qV1_cast]
  have h := (Rat.cast_le (K := ℝ)).mpr (show RHFrontier.Population.qV1 pop 80 ≤ (17903/1000 : ℚ) by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h.trans (by norm_num)


theorem pop_signed :
    (∫ u : ℝ, |inverseCosine (affineSpectrum pop 80) u| * log |u|) ≤ -(133/100 : ℝ) := by
  obtain ⟨hloglo,hloghi⟩ := log_three_eighths_bounds
  have hF0 := RHFrontier.Population.real_scalar_caps.1
  have hF00 : 0 ≤ nodalF0 pop 80 := by linarith
  have hV10 : 0 ≤ nodalV1 pop 80 := by unfold nodalV1; positivity
  have hpi : (6283/2000:ℝ) ≤ π := by linarith [pi_gt_d4]
  have hden : 2*(6283/2000:ℝ)^2 ≤ 2*π^2 := by nlinarith [pi_pos]
  have hvt := (div_le_div_of_nonneg_left hV10 (by norm_num : (0:ℝ)<2*(6283/2000:ℝ)^2) hden).trans
    (div_le_div_of_nonneg_right pop_V (by norm_num : (0:ℝ)≤2*(6283/2000:ℝ)^2))
  have hcenter := mul_le_mul hF0 (show (1+613/625:ℝ) ≤ 1-log (3/8:ℝ) by linarith)
    (by norm_num : (0:ℝ)≤1+613/625) hF00
  have hcoeff0 : 0 ≤ (1/9:ℝ)-log (3/8:ℝ)/3 := by linarith
  have hcoeff : (1/9:ℝ)-log (3/8:ℝ)/3 ≤ 1/9+(9809/10000:ℝ)/3 := by linarith
  have hmut := mul_le_mul pop_Mu hcoeff hcoeff0 (by norm_num)
  have hs := signed_log_affine_inverse_three_eighths pop 80
    (by rw [RHFrontier.Population.affineNodes_length]; norm_num) (by norm_num)
    (by rw [RHFrontier.Population.affineNodes_length]; exact RHFrontier.Population.terminal_zero)
  apply hs.trans
  unfold nodalSignedLogUpper
  linarith only [hvt, hcenter, hmut]

theorem const_cap {c J H S b j h s : ℝ}
    (hc : 0 ≤ c) (hcb : c ≤ b) (hJ : 0 ≤ J) (hJb : J ≤ j)
    (hH : 0 ≤ H) (hHb : H ≤ h) (hS : S ≤ s) :
    explicitConstant c J H S 16 ≤
      s+explicitPenalty*j*b*(13863/5000)/(1-2*(13863/5000)/42)+
       2*explicitPenalty*h/(16*(1-2*(13863/5000)/42))+(3/2500:ℝ) := by
  have hl : 0 ≤ log (16:ℝ) := log_nonneg (by norm_num)
  have hqlo : (0:ℝ) < 1-2*(13863/5000)/42 := by norm_num
  have hq : 1-2*(13863/5000)/42 ≤ mvBlockDenom 16 42 := by
    unfold mvBlockDenom
    linarith [log_sixteen_upper]
  have hp : 0 ≤ explicitPenalty := by norm_num [explicitPenalty]
  have hjc := mul_le_mul hJb hcb hc (hJ.trans hJb)
  have hjlog := mul_le_mul hjc log_sixteen_upper hl (mul_nonneg (hJ.trans hJb) (hc.trans hcb))
  have hnum := mul_le_mul_of_nonneg_left hjlog hp
  have hnum0 := mul_nonneg (mul_nonneg (mul_nonneg hp hJ) hc) hl
  have hdiv := (div_le_div_of_nonneg_left hnum0 hqlo hq).trans
    (div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hnum) hqlo.le)
  have hh := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*explicitPenalty*H)
      (by positivity : (0:ℝ) < 16 * (1-2*(13863/5000)/42))
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 16))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHb (by positivity))
      (by positivity))
  unfold explicitConstant
  rw [show explicitPenalty * j * b * (13863 / 5000) =
    explicitPenalty * (j * (b * (13863 / 5000))) by ring]
  linarith only [hdiv,hh,hS]

abbrev DP : ℝ := 1781488/1000000
abbrev UP : ℝ := 1681335/1000000
abbrev KP : ℝ := -(98/100)
abbrev DF : ℝ := 574071/625000
abbrev UF : ℝ := 3909/5000
abbrev KF : ℝ := -(862/1000)

theorem pop_residual (H : AnalyticInputs) (c t : ℝ)
    (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t) :
    explicitResidual c DP UP KP t < centralPrimeSum pop 80 (halfLogWidth c t) t := by
  obtain ⟨_,ha,hv0,hv1,hj⟩ := RHFrontier.Population.real_scalar_caps
  have hlen := RHFrontier.Population.affineNodes_length
  have hlast := RHFrontier.Population.terminal_zero
  let J := positiveLeak (affineSpectrum pop 80)
  let A := nodalH pop 80
  let D := nodalF0 pop 80 - explicitPenalty * J
  have hj0 : 0 ≤ J := by unfold J positiveLeak; positivity
  have ha0 : 0 ≤ A := by unfold A nodalH; positivity
  have hd : DP ≤ D := by
    have hs := RHFrontier.Population.population_denominator_lower
    unfold D J explicitPenalty
    linarith only [hs,hj]
  have hk : explicitConstant c J A (-(133/100)) 16 ≤ KP := by
    apply (const_cap (by linarith : 0 ≤ c) hc1 hj0 hj ha0 pop_H le_rfl).trans
    norm_num [explicitPenalty]
  have htransfer := RHFrontier.Analytic.actual_central_residual_lower_signed
    H.strip H.gw H.digamma H.zero H.zeroCount H.eta H.mv H.rh pop 80 80
    (by norm_num) (by norm_num) hlen hlast
    (by rw [hlen]; norm_num) (by unfold radius; rw [hlen]; norm_num)
    ha hv0 hv1 (pop_Mu.trans (by norm_num))
    1 (by norm_num) (by norm_num)
    (fun v => (RHFrontier.Population.window_amplitude_bound v).trans (by norm_num))
    c t 16 UP hc hc1 ht (by norm_num) (by norm_num)
    (population_norm H.brnorm) (by norm_num) (-(133/100)) pop_signed
    (show 0 ≤ D by exact (by norm_num : 0 ≤ DP).trans hd)
  exact (RHFrontier.Scalars.residual_cap_mono c t DP D UP _ KP (by linarith)
    (by linarith) hd hk).trans_lt htransfer


theorem fap_len : fapNodes.length = 401 := RH080Next.FapPV.Data.affineNodes_length

theorem fap_last : node fapNodes 400 = 0 := by
  unfold node fapNodes RH080Next.FapPV.Data.affineNodes
  rw [← RH080Next.FapPV.Data.nodes_length]
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  norm_num

/-- Re-check the same scalar interfaces against the exact original fixed nodes
inside the kernel, not by executing the original source-first C provider. -/
theorem fap_scalar_recheck : OldFapScalars := by
  open RHFrontier.Population RH080Next.ScalarInputBounds RH080Next.ScalarPositiveArea in
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← RHFrontier.Population.qF0_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr
      (show (999999999/1000000000 : ℚ) ≤ RHFrontier.Population.qF0 fapNodes 80 by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact le_trans (by norm_num) h
  · rw [← RH080Next.ScalarInputBounds.qMassA0_cast]
    exact_mod_cast (show RH080Next.ScalarInputBounds.qMassA0 fapNodes 80 ≤ 2 by decide +kernel)
  · rw [← RH080Next.ScalarInputBounds.qV0_cast]
    exact_mod_cast (show RH080Next.ScalarInputBounds.qV0 fapNodes ≤ 10 by decide +kernel)
  · rw [← RHFrontier.Population.qV1_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr
      (show RHFrontier.Population.qV1 fapNodes 80 ≤ (507714/125000 : ℚ) by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h.trans (by norm_num)
  · rw [← qMu_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr
      (show qMu fapNodes 80 ≤ (30963/125000 : ℚ) by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h.trans (by norm_num)
  · rw [RH080Next.Primal.positiveLeak_affineSpectrum_eq_nodalPositiveArea fapNodes 80
      (by rw [fap_len]; norm_num) (by norm_num)
      (by rw [fap_len]; norm_num) (by rw [fap_len]; exact fap_last)]
    rw [← RH080Next.ScalarPositiveArea.qPositiveArea_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr
      (show RH080Next.ScalarPositiveArea.qPositiveArea fapNodes 80 ≤
         (20371547/1000000000 : ℚ) by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h.trans (by norm_num)
  · rw [← qH_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr
      (show qH fapNodes 80 ≤ (57139/500000 : ℚ) by decide +kernel)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact h.trans (by norm_num)
  · intro v
    apply RH080Next.Primal.affineSpectrum_abs_le _ _ _ (by rw [fap_len]; norm_num) (by norm_num)
    intro j hj
    have hall : fapNodes.all (fun x : ℚ => decide (|x| ≤ 1)) = true := by decide +kernel
    have hall' : ∀ a ∈ fapNodes, |a| ≤ (1:ℚ) := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    simpa using RH080Next.ScalarInputBounds.node_abs_bound fapNodes 1 hall' j (by omega)

theorem fap_signed (h : OldFapScalars) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤ -(2303/2000 : ℝ) := by
  obtain ⟨hF,_,_,hV,_,_,_,_⟩ := h
  have hl : 2 ≤ fapNodes.length := by rw [fap_len]; norm_num
  have hh : node fapNodes (fapNodes.length-1) = 0 := by rw [fap_len]; exact fap_last
  obtain ⟨h2,h4,h6⟩ := RHFrontier.Exposure.moment_caps
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h2
  have h₄ := (Rat.cast_le (K := ℝ)).mpr h4
  have h₆ := (Rat.cast_le (K := ℝ)).mpr h6
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h₂ h₄ h₆
  rw [← RHFrontier.Moments.integral_sq_affineSpectrum_eq_qFullMoment fapNodes 80
    hl (by norm_num) hh] at h₂
  rw [← RHFrontier.Moments.integral_four_affineSpectrum_eq_qFullMoment fapNodes 80
    hl (by norm_num) hh] at h₄
  have h₆' := RHFrontier.Moments.integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper
    fapNodes 80 hl (by norm_num) hh
  exact (RHFrontier.SignedLog.signed_log_affine_quartic_le fapNodes 80 hl (by norm_num) hh).trans
    (RHFrontier.Scalars.half_taylor_signed_upper _ _ _ _ _ hF hV h₂ h₄ (h₆'.trans h₆))

theorem fap_residual (H : AnalyticInputs) (h : OldFapScalars) (c t : ℝ)
    (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ (852/1000:ℝ)) (ht : 42 ≤ t) :
    explicitResidual c DF UF KF t < centralPrimeSum fapNodes 80 (halfLogWidth c t) t := by
  have hs := fap_signed h
  obtain ⟨hf,ha,hv0,hv1,hmu,hj,hH,hW⟩ := h
  let J := positiveLeak (affineSpectrum fapNodes 80)
  let A := nodalH fapNodes 80
  let D := nodalF0 fapNodes 80 - explicitPenalty * J
  have hj0 : 0 ≤ J := by unfold J positiveLeak; positivity
  have ha0 : 0 ≤ A := by unfold A nodalH; positivity
  have hd : DF ≤ D := by
    unfold D J explicitPenalty
    linarith only [hf,hj]
  have hk : explicitConstant c J A (-(2303/2000)) 16 ≤ KF := by
    apply (const_cap (by linarith : 0 ≤ c) hc1 hj0 hj ha0 hH le_rfl).trans
    norm_num [explicitPenalty]
  have htransfer := RHFrontier.Analytic.actual_central_residual_lower_signed
    H.strip H.gw H.digamma H.zero H.zeroCount H.eta H.mv H.rh fapNodes 80 80
    (by norm_num) (by norm_num) fap_len fap_last
    (by rw [fap_len]; norm_num) (by unfold radius; rw [fap_len]; norm_num)
    ha hv0 (hv1.trans (by norm_num)) (hmu.trans (by norm_num))
    1 (by norm_num) (by norm_num) hW
    c t 16 UF hc (hc1.trans (by norm_num)) ht (by norm_num) (by norm_num)
    ((original_fap_norm H.brnorm).trans (by norm_num)) (by norm_num) (-(2303/2000)) hs
    (show 0 ≤ D by exact (by norm_num : 0 ≤ DF).trans hd)
  exact (RHFrontier.Scalars.residual_cap_mono c t DF D UF _ KF (by linarith)
    (by linarith) hd hk).trans_lt htransfer

#print axioms pop_residual
#print axioms fap_scalar_recheck
#print axioms fap_residual
end CubeCollars

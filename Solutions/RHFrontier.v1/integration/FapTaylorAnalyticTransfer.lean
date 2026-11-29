/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import ExplicitAnalyticTransfer
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.Analytic
open RH080Next.Explicit

/-! General signed-log variants of the original transfer. Every quantitative
allowance, source input and endpoint convention is unchanged. The supplied
signed-log bound is an actual integral inequality, proved for Fap from the
source-linked moment program in FapTaylorSignedLog. -/
theorem affine_zero_estimate_signed (hsource : SourceCMSZeroPartialSummationProofScheme)
    (hcount : SourceCMSZeroCounting) (hRH : RiemannHypothesis)
    (hD : SourceDLMFRealEtaIntegral)
    (nodes : List ℚ) (m : ℕ) (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0)
    (d L T0 U : ℝ) (hd : 0 < d) (hd1 : d ≤ (1/10:ℝ))
    (hT0e : exp 1 ≤ T0) (hT010 : T0 < 10) (hQ : cmsQ T0 = 0)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S) :
    Summable (realZeroFamily nodes m d L) ∧
    ‖(d:ℂ)*(∑' ρ : CMSZeroIndex, realZeroFamily nodes m d L ρ)‖ ≤
      U*log (1/d)+S+
      2*nodalMassA0 nodes m*((d/(2*π))*T0)*(1-log ((d/(2*π))*T0))+
      d*((3/10:ℝ)*nodalDerivativeTail nodes m+
        (3+(3/20:ℝ)*log (1/(d/(2*π))))*2*
          (nodalDerivativeCentral nodes m+nodalDerivativeTail nodes m)) := by
  let F := inverseCosine (affineSpectrum nodes m)
  let Δ := d/(2*π)
  let r := Δ*T0
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ1 : Δ ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2*π)).mpr
    linarith [Real.pi_gt_three]
  have hT0 : 0 < T0 := (exp_pos 1).trans_le hT0e
  have hr : 0 < r := mul_pos hΔ hT0
  have hr1 : r ≤ 1 := by
    have he : r*(2*π) = d*T0 := by dsimp [r,Δ]; field_simp
    have hh : d*T0 ≤ 1 := by nlinarith
    nlinarith [Real.pi_gt_three]
  have hadm := affine_CMSZeroAdmissible hcount nodes m hlen hm hlast d T0 hd hd1 hT0e hT010
  obtain ⟨hsum,hzero⟩ := mellin_zero_norm_bound hsource hcount hRH hD nodes m d L T0 hd hT0e hT010 hQ hadm
  have hcap : ∀ u ∈ Icc (0:ℝ) r, |F u| ≤ nodalMassA0 nodes m := by
    intro u hu
    exact (inverseCosine_abs_le_mass _ (integrable_affineSpectrum nodes m hlen hm) u).trans
      (integral_abs_affineSpectrum_le nodes m hlen hm)
  obtain ⟨hmi,hmain⟩ := truncated_log_density_le F (inverseCosine_even _)
    (integrable_inverseCosine_affineSpectrum nodes m hlen hm hlast)
    (integrable_signed_log_affine_inverse nodes m hlen hm hlast)
    U (nodalMassA0 nodes m) d r hU hd (by linarith) hr hr1 hcap
  have hmainEq : 4*π*cmsZeroMain F Δ T0 = 2*(∫ u in Ioi r, log (u/d)*|F u|) := by
    unfold cmsZeroMain
    change 4*π*(∫ u in Ioi r, log (u/(2*π*Δ))/(2*π)*|F u|) = _
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    have he : 2*π*Δ = d := by dsimp [Δ]; field_simp
    rw [he]
    field_simp
    ring
  have hlog := hS
  have hrem := affine_zero_remainder_normalized_le nodes m hlen hm hlast d r hd hΔ1 hr
  change ‖(d:ℂ)*(∑' ρ : CMSZeroIndex, realZeroFamily nodes m d L ρ)‖ ≤
    4*π*cmsZeroMain F Δ T0+2*d*cmsZeroRemainder (deriv F) Δ T0 at hzero
  rw [hmainEq] at hzero
  dsimp only [cmsZeroRemainder] at hzero
  refine ⟨hsum,?_⟩
  change ‖(d:ℂ)*(∑' ρ : CMSZeroIndex, realZeroFamily nodes m d L ρ)‖ ≤
    U*log (1/d)+S+
      2*nodalMassA0 nodes m*r*(1-log r)+
      d*((3/10:ℝ)*nodalDerivativeTail nodes m+
        (3+(3/20:ℝ)*log (1/Δ))*2*
          (nodalDerivativeCentral nodes m+nodalDerivativeTail nodes m))
  dsimp only [F,Δ,r] at hmain hzero ⊢
  nlinarith

theorem affine_zero_estimate_domain_signed
    (hsource : SourceCMSZeroPartialSummationProofScheme)
    (hcount : SourceCMSZeroCounting) (hRH : RiemannHypothesis)
    (hD : SourceDLMFRealEtaIntegral)
    (nodes : List ℚ) (m : ℕ) (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length-1) = 0)
    (hR : radius nodes m ≤ 10) (hA : nodalMassA0 nodes m ≤ 2)
    (hV0 : nodalV0 nodes ≤ 10) (hV1 : nodalV1 nodes m ≤ 50)
    (c t T0 U : ℝ) (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hT0e : exp 1 ≤ T0) (hT010 : T0 < 10) (hQ : cmsQ T0 = 0)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (hU2 : U ≤ 2) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S) :
    Summable (realZeroFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t)) ∧
    ‖((halfLogWidth c t:ℝ):ℂ)*
      (∑' ρ : CMSZeroIndex, realZeroFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t) ρ)‖ <
      U*(t/2-log (c*t/2))+S+(51/500000:ℝ) := by
  have hd := halfLogWidth_bounds c t hc hc1 ht
  have hsmall : halfLogWidth c t ≤ (1/50000000:ℝ) := by linarith
  obtain ⟨hsum,hzero⟩ := affine_zero_estimate_signed hsource hcount hRH hD nodes m hlen hm hlast
    (halfLogWidth c t) (t+halfLogWidth c t) T0 U hd.1 (by linarith) hT0e hT010 hQ hU S hS
  have hallow := zero_allowance_lt nodes m hR hA hV0 hV1 (halfLogWidth c t) T0
    hd.1 hsmall ((exp_pos 1).trans_le hT0e) hT010.le
  have hlog := log_inverse_halfLogWidth_upper c t hc hc1 ht
  have hU0 : 0 ≤ U := (integral_nonneg (fun u : ℝ => abs_nonneg _)).trans hU
  have hmul := mul_le_mul_of_nonneg_left hlog hU0
  refine ⟨hsum,?_⟩
  nlinarith

theorem actual_mangoldt_lower_domain_signed
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hRH : RiemannHypothesis)
    (nodes : List ℚ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hlen : nodes.length = 5*n+1) (hlast : node nodes (5*n) = 0)
    (hR : radius nodes m ≤ 10) (hA : nodalMassA0 nodes m ≤ 2)
    (hV0 : nodalV0 nodes ≤ 10) (hV1 : nodalV1 nodes m ≤ 50)
    (hMu : nodalMu2Upper nodes m ≤ 200)
    (c t T0 U : ℝ) (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hT0e : exp 1 ≤ T0) (hT010 : T0 < 10) (hQ : cmsQ T0 = 0)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (hU2 : U ≤ 2) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S) :
    Summable (weightedMangoldtFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t)) ∧
    poleScale c t*nodalF0 nodes m-U*(t/2-log (c*t/2))-
      S-(11/100000:ℝ) <
      ∑' k : CMSPrimeIndex, weightedMangoldtFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t) k := by
  let d := halfLogWidth c t
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  have hpositive := mellin_positive_frequency_domain c t (radius nodes m) hc hc1 ht hR
  obtain ⟨hsum,hzeros,hEq⟩ := source_RH_affine_mellin_identity hBR hCMS hDigamma hRH
    nodes m n hm hmn hlen hlast d (t+d) hd hpositive
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hlen2 : 2 ≤ nodes.length := by rw [hlen]; omega
  have hlast' : node nodes (nodes.length-1) = 0 := by rw [hlen,Nat.add_sub_cancel]; exact hlast
  have hMu0 : 0 ≤ nodalMu2Upper nodes m :=
    (integral_nonneg (fun v : ℝ => mul_nonneg (sq_nonneg v) (abs_nonneg _))).trans
      (integral_sq_abs_affineSpectrum_le nodes m hlen2 hm hlast')
  have hpole := actual_mellin_pole_lower_domain nodes m hlen2 hm hlast' hR hMu0 hMu c t hc hc1 ht
  have hzero := (affine_zero_estimate_domain_signed hZero hCount hRH hEta nodes m hlen2 hm hlast'
    hR hA hV0 hV1 c t T0 U hc hc1 ht hT0e hT010 hQ hU hU2 S hS).2
  have htriv := (trivial_integral_bound_domain nodes m hlen2 hm hR hA c t hc hc1 ht).2
  have hre := congrArg Complex.re hEq
  simp only [Complex.ofReal_re,Complex.sub_re] at hre
  have hRe := Complex.re_le_norm ((d:ℂ)*(∑' ρ : CMSZeroIndex, realZeroFamily nodes m d (t+d) ρ))
  have hpEq : d*exp ((t+d)/2) = poleScale c t := by
    unfold poleScale
    rw [show (t+d)/2 = t/2+d/2 by ring]
  rw [hpEq] at hre
  have hTle := le_abs_self (∫ y in exp ((t+d)-radius nodes m*d)..exp ((t+d)+radius nodes m*d),
    trivialYIntegrand nodes m d (t+d) y)
  refine ⟨hsum,?_⟩
  change poleScale c t*nodalF0 nodes m-U*(t/2-log (c*t/2))-
    S-(11/100000:ℝ) <
      ∑' k : CMSPrimeIndex, weightedMangoldtFamily nodes m d (t+d) k
  change ‖(d:ℂ)*(∑' ρ : CMSZeroIndex, realZeroFamily nodes m d (t+d) ρ)‖ < _ at hzero
  change |∫ y in exp ((t+d)-radius nodes m*d)..exp ((t+d)+radius nodes m*d),
    trivialYIntegrand nodes m d (t+d) y| < _ at htriv
  nlinarith

theorem actual_mangoldt_lower_signed
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hRH : RiemannHypothesis)
    (nodes : List ℚ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hlen : nodes.length = 5*n+1) (hlast : node nodes (5*n) = 0)
    (hR : radius nodes m ≤ 10) (hA : nodalMassA0 nodes m ≤ 2)
    (hV0 : nodalV0 nodes ≤ 10) (hV1 : nodalV1 nodes m ≤ 50)
    (hMu : nodalMu2Upper nodes m ≤ 200)
    (c t U : ℝ) (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (hU2 : U ≤ 2) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S) :
    Summable (weightedMangoldtFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t)) ∧
    poleScale c t*nodalF0 nodes m-U*(t/2-log (c*t/2))-
      S-(11/100000:ℝ) <
      ∑' k : CMSPrimeIndex, weightedMangoldtFamily nodes m (halfLogWidth c t) (t+halfLogWidth c t) k := by
  obtain ⟨T0,hT0e,hT09,hT010,hQ⟩ := cms_zero_count_root_exists
  exact actual_mangoldt_lower_domain_signed hBR hCMS hDigamma hZero hCount hEta hRH
    nodes m n hm hmn hlen hlast hR hA hV0 hV1 hMu c t T0 U hc hc1 ht hT0e hT010 hQ hU hU2 S hS

theorem actual_central_residual_lower_signed
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (nodes : List ℚ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hlen : nodes.length = 5*n+1) (hlast : node nodes (5*n) = 0)
    (hmN : m < nodes.length-1)
    (hR : radius nodes m ≤ 10) (hA : nodalMassA0 nodes m ≤ 2)
    (hV0 : nodalV0 nodes ≤ 10) (hV1 : nodalV1 nodes m ≤ 50)
    (hMu : nodalMu2Upper nodes m ≤ 200)
    (M : ℝ) (hM0 : 0 ≤ M) (hM2 : M ≤ 2)
    (hW : ∀ v : ℝ, |affineSpectrum nodes m v| ≤ M)
    (c t k U : ℝ) (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hk : 1 ≤ k) (hk16 : k ≤ 16)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (hU2 : U ≤ 2) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S)
    (hD : 0 ≤ nodalF0 nodes m-explicitPenalty*IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m)) :
    explicitResidual c
      (nodalF0 nodes m-explicitPenalty*IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m)) U
      (explicitConstant c (IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m))
        (nodalH nodes m) (S) k) t <
      centralPrimeSum nodes m (halfLogWidth c t) t := by
  let d := halfLogWidth c t
  let L := t+d
  let J := IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m)
  let H := nodalH nodes m
  let A := ∑' p : CMSPrimeIndex, weightedMangoldtFamily nodes m d L p
  let powers := ∑' p : CMSPrimeIndex, RH080Next.Primal.actualNonprimeMangoldtFamily nodes m d L p
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hlen2 : 2 ≤ nodes.length := by rw [hlen]; omega
  have hlast' : node nodes (nodes.length-1) = 0 := by rw [hlen,Nat.add_sub_cancel]; exact hlast
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  have hR0 : 0 ≤ radius nodes m := by unfold radius; positivity
  have hpositive := mellin_positive_frequency_domain c t (radius nodes m) hc hc1 ht hR
  have hell := (mv_block_parameters c t k hc hc1 ht hk hk16).1
  have hMellin := (actual_mangoldt_lower_signed hBR hCMS hDigamma hZero hCount hEta hRH
    nodes m n hm hmn hlen hlast hR hA hV0 hV1 hMu c t U hc hc1 ht hU hU2 S hS).2
  have hArithmetic := (RH080Next.Primal.actual_full_arithmetic_wing_bound hMV nodes m hlen2 hm hmN hlast'
    d L (mvBlockLength c t k) hd hpositive hell).2
  have hPower := (RH080Next.Primal.actual_nonprimeMangoldt_lt nodes m hlen2 hm c t M hc hc1 ht hR hM0 hM2 hW).2
  have hJ0 : 0 ≤ J := by
    unfold J IEANTN.CMSFunctional.positiveLeak
    apply integral_nonneg
    intro v
    exact le_max_left _ _
  have hH0 : 0 ≤ H := by dsimp [H,nodalH]; positivity
  have hMVlin := mv_wing_allowance_linearized c t (radius nodes m) k J H hc hc1 ht hR0 hR hk hk16 hJ0 hH0
  have hCentral : RH080Next.Primal.centralPrimePart nodes m d L = centralPrimeSum nodes m d t := by
    unfold RH080Next.Primal.centralPrimePart centralPrimeSum
    dsimp [L]
    rw [show t+d-d = t by ring,show t+d+d = t+2*d by ring]
  rw [hCentral] at hArithmetic
  have hUpper : A ≤ centralPrimeSum nodes m d t+explicitPenalty*poleScale c t*J+
      explicitPenalty*J*c*log k/mvBlockDenom k 42+2*explicitPenalty*H/(k*mvBlockDenom k 42)+powers := by
    change A ≤ centralPrimeSum nodes m d t+_+_+powers at hArithmetic
    change _ ≤ explicitPenalty*poleScale c t*J+
      explicitPenalty*J*c*log k/mvBlockDenom k 42+2*explicitPenalty*H/(k*mvBlockDenom k 42) at hMVlin
    linarith
  have hF02 : nodalF0 nodes m ≤ 2 := by
    rw [←integral_affineSpectrum nodes m hm]
    exact (integral_mono (integrable_affineSpectrum nodes m hlen2 hm)
      (integrable_affineSpectrum nodes m hlen2 hm).abs (fun v => le_abs_self _)).trans
      ((integral_abs_affineSpectrum_le nodes m hlen2 hm).trans hA)
  have hD2 : nodalF0 nodes m-explicitPenalty*J ≤ 2 := by
    have hh : 0 ≤ explicitPenalty*J := by unfold explicitPenalty; positivity
    linarith
  exact explicit_budget_assembly c t (nodalF0 nodes m) J H U
    (S) k (poleScale c t) A
    (centralPrimeSum nodes m d t) powers hD hD2
    (poleScale_lower c t hc hc1 ht) hMellin hUpper hPower

theorem actual_prime_interval_of_residual_signed
    (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (nodes : List ℚ) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hlen : nodes.length = 5*n+1) (hlast : node nodes (5*n) = 0)
    (hmN : m < nodes.length-1)
    (hR : radius nodes m ≤ 10) (hA : nodalMassA0 nodes m ≤ 2)
    (hV0 : nodalV0 nodes ≤ 10) (hV1 : nodalV1 nodes m ≤ 50)
    (hMu : nodalMu2Upper nodes m ≤ 200)
    (M : ℝ) (hM0 : 0 ≤ M) (hM2 : M ≤ 2)
    (hW : ∀ v : ℝ, |affineSpectrum nodes m v| ≤ M)
    (c t k U : ℝ) (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hk : 1 ≤ k) (hk16 : k ≤ 16)
    (hU : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u|) ≤ U) (hU2 : U ≤ 2) (S : ℝ)
    (hS : (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤ S)
    (hD : 0 ≤ nodalF0 nodes m-explicitPenalty*IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m))
    (hResidual : (1/1000000:ℝ) ≤ explicitResidual c
      (nodalF0 nodes m-explicitPenalty*IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m)) U
      (explicitConstant c (IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m))
        (nodalH nodes m) (S) k) t) :
    ∃ p : ℕ, Nat.Prime p ∧ exp t < (p:ℝ) ∧
      (p:ℝ) < exp t+c*sqrt (exp t)*log (exp t) := by
  have hLower := actual_central_residual_lower_signed hBR hCMS hDigamma hZero hCount hEta hMV hRH
    nodes m n hm hmn hlen hlast hmN hR hA hV0 hV1 hMu M hM0 hM2 hW c t k U hc hc1 ht hk hk16 hU hU2 S hS hD
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  obtain ⟨p,hp,hlo,hhi⟩ := strict_prime_of_central_lower nodes m (halfLogWidth c t) t M _
    ht hd.le hM0 hM2 hW hResidual hLower.le
  rw [central_right_endpoint c t hc ht] at hhi
  exact ⟨p,hp,hlo,hhi⟩

#print axioms affine_zero_estimate_signed
#print axioms affine_zero_estimate_domain_signed
#print axioms actual_mangoldt_lower_domain_signed
#print axioms actual_mangoldt_lower_signed
#print axioms actual_central_residual_lower_signed
#print axioms actual_prime_interval_of_residual_signed
end RHFrontier.Analytic

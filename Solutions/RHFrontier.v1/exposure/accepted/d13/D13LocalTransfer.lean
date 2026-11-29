/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import FrontierPrimitivePack
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace FixedFap
open RH080Next.Explicit RHFrontier.Analytic
theorem local_wing (c t R k J H : ℝ)
    (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t)
    (hR0 : 0 ≤ R) (hR : R ≤ 10) (hk : 1 ≤ k) (hk16 : k ≤ 16)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) :
    (2*exteriorPrimeWeight (halfLogWidth c t) (t+halfLogWidth c t) R*
        halfLogWidth c t*exp ((t+halfLogWidth c t)+R*halfLogWidth c t)/
        log (mvBlockLength c t k))*J+
    (4*exteriorPrimeWeight (halfLogWidth c t) (t+halfLogWidth c t) R*
        mvBlockLength c t k/log (mvBlockLength c t k))*H ≤
      (400001/100000:ℝ)*poleScale c t*J+
      (400001/100000:ℝ)*J*c*log k/mvBlockDenom k t+
      2*(400001/100000:ℝ)*H/(k*mvBlockDenom k t) := by
  let B : ℝ := 400001/100000
  let q := mvBlockDenom k t
  have ht0 : 0 < t := by linarith
  have hk0 : 0 < k := by linarith
  have hlog : 0 ≤ log k := log_nonneg hk
  obtain ⟨hell,helog,hq,_,_⟩ := mv_block_parameters c t k hc hc1 ht hk hk16
  obtain ⟨hLead,hEnd⟩ := mv_wing_coefficients c t R k hc hc1 ht hR0 hR hk hk16
  have hc0 : 0 ≤ c := by linarith
  have hq1 : q ≤ 1 := by
    have hh : 0 ≤ 2*log k/t := by positivity
    dsimp [q,mvBlockDenom]
    linarith
  have hdiff : 0 ≤ B/q-B := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hq).mpr
    dsimp [B]
    nlinarith
  have hqt : q*t = t-2*log k := by dsimp [q,mvBlockDenom]; field_simp
  have hdiffeq : B/q-B = 2*B*log k/(t*q) := by
    apply (eq_div_iff (mul_ne_zero ht0.ne' (show q ≠ 0 from hq.ne'))).mpr
    calc
      (B/q-B)*(t*q) = B*t-B*(q*t) := by field_simp [show q ≠ 0 from hq.ne'] <;> ring
      _ = 2*B*log k := by rw [hqt]; ring
  have hp := poleScale_upper c t hc hc1 ht
  have hp0 : 0 ≤ poleScale c t := by
    have hd := (halfLogWidth_bounds c t hc hc1 ht).1
    unfold poleScale
    positivity
  have hExtra : (B/q-B)*poleScale c t*J ≤ B*J*c*log k/q := by
    have h0 := mul_le_mul_of_nonneg_left hp hdiff
    have h1 := mul_le_mul_of_nonneg_right h0 hJ
    have heq : (B/q-B)*(c*t/2)*J = B*J*c*log k/q := by rw [hdiffeq]; field_simp <;> ring
    rw [heq] at h1
    exact h1
  have hEnd0 : (B/q)*(2/k)*H ≤ 2*B*H/(k*q) := by
    ring_nf
    exact le_rfl
  have hL := mul_le_mul_of_nonneg_right hLead hJ
  have hE := mul_le_mul_of_nonneg_right hEnd hH
  change _ ≤ (B/q)*poleScale c t*J at hL
  change _ ≤ (B/q)*(2/k)*H at hE
  have hCombine : (B/q)*poleScale c t*J ≤ B*poleScale c t*J+B*J*c*log k/q := by
    nlinarith
  change _ ≤ B*poleScale c t*J+B*J*c*log k/q+2*B*H/(k*q)
  linarith


def localConstant (c J H S k t : ℝ) : ℝ :=
  S+explicitPenalty*J*c*log k/mvBlockDenom k t+
    2*explicitPenalty*H/(k*mvBlockDenom k t)+(3/2500:ℝ)

/-- Assembly of the unchanged 0.0012 budget. The two inequalities here are
application lemmas for the ACTUAL Mangoldt and prime decomposition, not new
analytic source predicates: the complete consumer supplies them from the
proved Mellin/zero/pole/trivial/MV/prime-power paths. The only loss in this
last algebra is at most 2e-6 from the proved pole-scale linearization. -/
theorem local_assembly (c t F0 J H U S k P A C powers : ℝ)
    (hD0 : 0 ≤ F0-explicitPenalty*J) (hD2 : F0-explicitPenalty*J ≤ 2)
    (hP : c*t/2-(1/1000000:ℝ) ≤ P)
    (hMellin : P*F0-U*(t/2-log (c*t/2))-S-(11/100000:ℝ) < A)
    (hArithmetic : A ≤ C+explicitPenalty*P*J+
      explicitPenalty*J*c*log k/mvBlockDenom k t+
      2*explicitPenalty*H/(k*mvBlockDenom k t)+powers)
    (hPowers : powers < (1/1000:ℝ)) :
    explicitResidual c (F0-explicitPenalty*J) U (localConstant c J H S k t) t < C := by
  have hlin := mul_le_mul_of_nonneg_right hP hD0
  have hDerr : (F0-explicitPenalty*J)/1000000 ≤ (2/1000000:ℝ) := by linarith
  unfold explicitResidual localConstant
  nlinarith


theorem local_central_lower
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
      (localConstant c (IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m))
        (nodalH nodes m) (S) k t) t <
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
  have hMVlin := local_wing c t (radius nodes m) k J H hc hc1 ht hR0 hR hk hk16 hJ0 hH0
  have hCentral : RH080Next.Primal.centralPrimePart nodes m d L = centralPrimeSum nodes m d t := by
    unfold RH080Next.Primal.centralPrimePart centralPrimeSum
    dsimp [L]
    rw [show t+d-d = t by ring,show t+d+d = t+2*d by ring]
  rw [hCentral] at hArithmetic
  have hUpper : A ≤ centralPrimeSum nodes m d t+explicitPenalty*poleScale c t*J+
      explicitPenalty*J*c*log k/mvBlockDenom k t+2*explicitPenalty*H/(k*mvBlockDenom k t)+powers := by
    change A ≤ centralPrimeSum nodes m d t+_+_+powers at hArithmetic
    change _ ≤ explicitPenalty*poleScale c t*J+
      explicitPenalty*J*c*log k/mvBlockDenom k t+2*explicitPenalty*H/(k*mvBlockDenom k t) at hMVlin
    linarith
  have hF02 : nodalF0 nodes m ≤ 2 := by
    rw [←integral_affineSpectrum nodes m hm]
    exact (integral_mono (integrable_affineSpectrum nodes m hlen2 hm)
      (integrable_affineSpectrum nodes m hlen2 hm).abs (fun v => le_abs_self _)).trans
      ((integral_abs_affineSpectrum_le nodes m hlen2 hm).trans hA)
  have hD2 : nodalF0 nodes m-explicitPenalty*J ≤ 2 := by
    have hh : 0 ≤ explicitPenalty*J := by unfold explicitPenalty; positivity
    linarith
  exact local_assembly c t (nodalF0 nodes m) J H U
    (S) k (poleScale c t) A
    (centralPrimeSum nodes m d t) powers hD hD2
    (poleScale_lower c t hc hc1 ht) hMellin hUpper hPower

theorem local_prime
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
      (localConstant c (IEANTN.CMSFunctional.positiveLeak (affineSpectrum nodes m))
        (nodalH nodes m) (S) k t) t) :
    ∃ p : ℕ, Nat.Prime p ∧ exp t < (p:ℝ) ∧
      (p:ℝ) < exp t+c*sqrt (exp t)*log (exp t) := by
  have hLower := local_central_lower hBR hCMS hDigamma hZero hCount hEta hMV hRH
    nodes m n hm hmn hlen hlast hmN hR hA hV0 hV1 hMu M hM0 hM2 hW c t k U hc hc1 ht hk hk16 hU hU2 S hS hD
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  obtain ⟨p,hp,hlo,hhi⟩ := strict_prime_of_central_lower nodes m (halfLogWidth c t) t M _
    ht hd.le hM0 hM2 hW hResidual hLower.le
  rw [central_right_endpoint c t hc ht] at hhi
  exact ⟨p,hp,hlo,hhi⟩


#print axioms local_prime
end FixedFap

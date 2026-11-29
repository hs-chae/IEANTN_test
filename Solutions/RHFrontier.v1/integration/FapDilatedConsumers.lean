/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapTaylorAnalyticTransfer
import FapTaylorSignedLog
import FapDilatedResiduals
import FapDilatedSignedLog
import FFTFapMainNumerics
import ExplicitCMSKernelConsumers
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.FapDilated
open RH080Next RH080Next.Explicit RH080Next.ExplicitProfiles RH080Next.FiniteGap

private theorem fap_last : node fapNodes 400 = 0 := by
  unfold node fapNodes RH080Next.FapPV.Data.affineNodes
  rw [← RH080Next.FapPV.Data.nodes_length]
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  norm_num

/-- Extended slabs using the same original Fap witness and source norm. -/
def FapDilatedSlabCase (c t : ℝ) : Prop :=
  (c = 4/5 ∧ t ∈ Icc (42:ℝ) 182) ∨
  (c = 37/50 ∧ t ∈ Icc (42:ℝ) 67) ∨
  (c = 3/4 ∧ t ∈ Icc (42:ℝ) 76)

private theorem widen_prime_interval (x a b : ℝ) (hx : 1 ≤ x) (hab : a ≤ b)
    (h : ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+a*sqrt x*log x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+b*sqrt x*log x := by
  obtain ⟨p,hp,hlo,hhi⟩ := h
  refine ⟨p,hp,hlo,hhi.trans_le ?_⟩
  gcongr
  exact log_nonneg hx

private theorem log_slab_of_large (x T : ℝ) (hx : exp 42 ≤ x) (hX : x ≤ exp T) :
    log x ∈ Icc (42:ℝ) T := by
  have hpos : 0 < x := (exp_pos 42).trans_le hx
  constructor
  · apply exp_le_exp.mp
    rwa [exp_log hpos]
  · apply exp_le_exp.mp
    rwa [exp_log hpos]

section AnalyticInputs
variable (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
include hBR hCMS hDigamma hZero hCount hEta hMV hRH

theorem fap_dilated_strict_interval_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤ fapOriginalNormCap)
    (hSigned : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(241/200:ℝ))
    (c t : ℝ) (hCase : FapDilatedSlabCase c t) :
    ∃ p : ℕ, Nat.Prime p ∧ exp t < (p:ℝ) ∧ (p:ℝ) < exp t+c*sqrt (exp t)*log (exp t) := by
  obtain ⟨hF,hA,hV0,hV1,hmu,hJ,hH,hW⟩ := fap_source_finite_caps
  have hdom : (1/2:ℝ) ≤ c ∧ c ≤ 4/5 ∧ 42 ≤ t := by
    rcases hCase with ⟨rfl,ht⟩ | ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · exact ⟨by norm_num,by norm_num,ht.1⟩
    · exact ⟨by norm_num,by norm_num,ht.1⟩
    · exact ⟨by norm_num,by norm_num,ht.1⟩
  let J := IEANTN.CMSFunctional.positiveLeak (affineSpectrum fapNodes 80)
  let H := nodalH fapNodes 80
  let D := nodalF0 fapNodes 80-explicitPenalty*J
  let K := explicitConstant c J H (-(241/200:ℝ)) 16
  have hJ0 : 0 ≤ J := by unfold J IEANTN.CMSFunctional.positiveLeak; apply integral_nonneg; intro v; exact le_max_left _ _
  have hH0 : 0 ≤ H := by unfold H nodalH; positivity
  have hDcap : (574071/625000:ℝ) ≤ D := fap_denominator_lower _ _ hF hJ
  have hResidual : (1/1000000:ℝ) ≤ explicitResidual c D (3909/5000) K t := by
    rcases hCase with ⟨rfl,ht⟩ | ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · exact RHFrontier.DilatedScalars.residual_08_182 D K t hDcap
        (RHFrontier.DilatedScalars.constant_cap_08 _ _ _ _
          (by norm_num) (by norm_num) hJ hH (by norm_num)) ht
    · exact RHFrontier.CoupledScalars.residual_074_67 D K t hDcap
        (RHFrontier.CoupledScalars.constant_cap_074 _ _ _ _
          (by norm_num) (by norm_num) hJ hH (by norm_num)) ht
    · exact RHFrontier.CoupledScalars.residual_075_76 D K t hDcap
        (RHFrontier.CoupledScalars.constant_cap_075 _ _ _ _
          (by norm_num) (by norm_num) hJ hH (by norm_num)) ht
  have hNorm' : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤ (3909/5000:ℝ) :=
    hNorm.trans (by norm_num [fapOriginalNormCap])
  apply RHFrontier.Analytic.actual_prime_interval_of_residual_signed hBR hCMS hDigamma hZero hCount hEta hMV hRH
    fapNodes 80 80 (by norm_num) (by norm_num)
    (by rw [FapPV.Data.affineNodes_length]) fap_last
    (by rw [FapPV.Data.affineNodes_length] ; norm_num)
    (by unfold radius; rw [FapPV.Data.affineNodes_length] ; norm_num) hA hV0
    (hV1.trans (by norm_num)) (hmu.trans (by norm_num))
    1 (by norm_num) (by norm_num) hW c t 16 (3909/5000) hdom.1 (by linarith [hdom.2.1]) hdom.2.2
    (by norm_num) (by norm_num) hNorm' (by norm_num)
    (-(241/200:ℝ)) hSigned (by change 0 ≤ D; linarith) hResidual

end AnalyticInputs
section FullRange
variable (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (hgap : HistoricalFiniteGap)
include hBR hCMS hDigamma hZero hCount hEta hMV hRH hgap

theorem fap_dilated_08_full_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤ fapOriginalNormCap)
    (hSigned : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(241/200:ℝ))
    (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 182) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(4/5:ℝ)*sqrt x*log x := by
  by_cases hs : x ≤ exp 42
  · simpa only [show (8/10:ℝ) = 4/5 by norm_num] using finite_open_08_through_exp42 hgap x hx hs
  have hpos : 0 < x := by linarith
  have hl := log_slab_of_large x 182 (le_of_not_ge hs) hX
  simpa only [exp_log hpos] using
    fap_dilated_strict_interval_of_norm hBR hCMS hDigamma hZero hCount hEta hMV hRH hNorm hSigned
      (4/5) (log x) (Or.inl ⟨rfl,hl⟩)

/-- Extended all-real Fap 0.74 interval through exp67, starting at eleven. -/
theorem fap_dilated_074_full_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤ fapOriginalNormCap)
    (hSigned : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(241/200:ℝ))
    (x : ℝ) (hx : 11 ≤ x) (hX : x ≤ exp 67) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(37/50:ℝ)*sqrt x*log x := by
  by_cases hs : x ≤ exp 42
  · simpa only [show (74/100:ℝ) = 37/50 by norm_num] using historical_gap_implies_074 hgap x hx (hs.trans exp42_lt_historical_cutoff.le)
  have hpos : 0 < x := by linarith
  have hl := log_slab_of_large x 67 (le_of_not_ge hs) hX
  simpa only [exp_log hpos] using
    fap_dilated_strict_interval_of_norm hBR hCMS hDigamma hZero hCount hEta hMV hRH hNorm hSigned
      (37/50) (log x) (Or.inr (Or.inl ⟨rfl,hl⟩))

/-- Extended all-real Fap 0.75 interval through exp76, starting at eleven. -/
theorem fap_dilated_075_full_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤ fapOriginalNormCap)
    (hSigned : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(241/200:ℝ))
    (x : ℝ) (hx : 11 ≤ x) (hX : x ≤ exp 76) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p:ℝ) ∧ (p:ℝ) < x+(3/4:ℝ)*sqrt x*log x := by
  by_cases hs : x ≤ exp 42
  · exact widen_prime_interval x (74/100) (3/4) (by linarith) (by norm_num)
      (historical_gap_implies_074 hgap x hx (hs.trans exp42_lt_historical_cutoff.le))
  have hpos : 0 < x := by linarith
  have hl := log_slab_of_large x 76 (le_of_not_ge hs) hX
  simpa only [exp_log hpos] using
    fap_dilated_strict_interval_of_norm hBR hCMS hDigamma hZero hCount hEta hMV hRH hNorm hSigned
      (3/4) (log x) (Or.inr (Or.inr ⟨rfl,hl⟩))

end FullRange

section SourceInputs
variable (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis) (hgap : HistoricalFiniteGap)
include hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH hgap

/-- Source-closed actual-prime result: unchanged original C norm and actual C
moment outputs jointly provide the stronger signed-log budget. All original
analytic and historical source inputs remain explicit. -/
theorem source_fap_dilated_08_full (x : ℝ) (hx : 4 ≤ x) (hX : x ≤ exp 182) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
      (p : ℝ) < x + (4/5 : ℝ) * sqrt x * log x := by
  have hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      fapOriginalNormCap := by
    simpa only [fapNodes, fapOriginalNormCap] using
      RH080Next.FFTPV.FapMain.source_first_actual_norm hBRNorm
  have hNorm' : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      (3909 / 5000 : ℝ) := hNorm.trans (by norm_num [fapOriginalNormCap])
  have hS := RHFrontier.NormCoupling.fap_source_dilated_signed_log_cap hNorm'
  exact fap_dilated_08_full_of_norm hBR hCMS hDigamma cms_zero_partial_summation_kernel
    hCount hEta hMV hRH hgap hNorm hS x hx hX

/-- Source-closed actual-prime result: unchanged original C norm and actual C
moment outputs jointly provide the stronger signed-log budget. All original
analytic and historical source inputs remain explicit. -/
theorem source_fap_dilated_074_full (x : ℝ) (hx : 11 ≤ x) (hX : x ≤ exp 67) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
      (p : ℝ) < x + (37/50 : ℝ) * sqrt x * log x := by
  have hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      fapOriginalNormCap := by
    simpa only [fapNodes, fapOriginalNormCap] using
      RH080Next.FFTPV.FapMain.source_first_actual_norm hBRNorm
  have hNorm' : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      (3909 / 5000 : ℝ) := hNorm.trans (by norm_num [fapOriginalNormCap])
  have hS := RHFrontier.NormCoupling.fap_source_dilated_signed_log_cap hNorm'
  exact fap_dilated_074_full_of_norm hBR hCMS hDigamma cms_zero_partial_summation_kernel
    hCount hEta hMV hRH hgap hNorm hS x hx hX

/-- Source-closed actual-prime result: unchanged original C norm and actual C
moment outputs jointly provide the stronger signed-log budget. All original
analytic and historical source inputs remain explicit. -/
theorem source_fap_dilated_075_full (x : ℝ) (hx : 11 ≤ x) (hX : x ≤ exp 76) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
      (p : ℝ) < x + (3/4 : ℝ) * sqrt x * log x := by
  have hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      fapOriginalNormCap := by
    simpa only [fapNodes, fapOriginalNormCap] using
      RH080Next.FFTPV.FapMain.source_first_actual_norm hBRNorm
  have hNorm' : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      (3909 / 5000 : ℝ) := hNorm.trans (by norm_num [fapOriginalNormCap])
  have hS := RHFrontier.NormCoupling.fap_source_dilated_signed_log_cap hNorm'
  exact fap_dilated_075_full_of_norm hBR hCMS hDigamma cms_zero_partial_summation_kernel
    hCount hEta hMV hRH hgap hNorm hS x hx hX

end SourceInputs

#print axioms fap_dilated_strict_interval_of_norm
#print axioms fap_dilated_08_full_of_norm
#print axioms fap_dilated_074_full_of_norm
#print axioms fap_dilated_075_full_of_norm
end RHFrontier.FapDilated

#print axioms RHFrontier.FapDilated.source_fap_dilated_08_full
#print axioms RHFrontier.FapDilated.source_fap_dilated_074_full
#print axioms RHFrontier.FapDilated.source_fap_dilated_075_full

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex), IEANTN RH frontier research team
-/
import PopulationFrontierSourceFinal
import ExplicitCMSKernelConsumers
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.PopulationFFT.Standalone
open RH080Next.Explicit IEANTN.CMSFunctional RHFrontier.Population

/-! Additive standalone theorem with the identical ANT argument and analytic
premises as PopulationAffineConsumers.population_line_of_norm. No old-envelope
imports, old N24 certificates or frozen source edits are needed for this result. -/
def normCap : ℝ := 1681335 / 1000000
def populationLine (α : ℝ) : ℝ := 9438 / 10000 + (11199 / 10000)*α

section AnalyticInputs
variable (hBR : SourceBRFourierNormStrip) (hCMS : SourceCMSGuinandWeil)
    (hDigamma : SourceDLMFDigammaIntegral) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
include hBR hCMS hDigamma hCount hEta hMV hRH

/-- Mathematical population consumer of the changed fixed witness. It is an
`of_norm` theorem until the independently developed new source execution and
FFT output provider is supplied; no source-first completion is asserted here. -/
theorem population_line_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum Data.affineNodes 80) u|) ≤ normCap)
    (α : ℝ) (hα : 0 ≤ α) : GoodCoefficient α (populationLine α) := by
  obtain ⟨hF, hA, hV0, hV1, hJ⟩ := real_scalar_caps
  let D := nodalF0 Data.affineNodes 80 -
    4 * IEANTN.CMSFunctional.positiveLeak (affineSpectrum Data.affineNodes 80)
  let c := populationLine α
  have hc : 0 < c := by dsimp [c, populationLine]; nlinarith
  have hbase : α < (c * D - normCap) / (2 * (498767 / 500000 : ℝ)) := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (498767 / 500000 : ℝ))).mpr
    have hmul := mul_le_mul_of_nonneg_left population_denominator_lower hc.le
    have hmargin : α * (2 * (498767 / 500000 : ℝ)) <
        c * (17814886 / 10000000 : ℝ) - normCap := by
      dsimp [c, populationLine, normCap]
      nlinarith
    change c * (17814886 / 10000000 : ℝ) ≤ c * D at hmul
    linarith
  exact actual_population_goodCoefficient hBR hCMS hDigamma
    cms_zero_partial_summation_kernel hCount hEta hMV hRH
    Data.affineNodes 80 80 (by norm_num) (by norm_num)
    (by rw [affineNodes_length]) terminal_zero
    (by rw [affineNodes_length]; norm_num)
    (by unfold radius; rw [affineNodes_length]; norm_num)
    hA hV0 hV1 (498767 / 500000) normCap c α
    (by norm_num) window_amplitude_bound hNorm hc hbase

end AnalyticInputs

theorem source_first_population_line
    (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (α : ℝ) (hα : 0 ≤ α) : GoodCoefficient α (populationLine α) :=
  population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH
    (SourceFinal.source_first_actual_norm hBRNorm) α hα

theorem kernel_only_population_line
    (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (α : ℝ) (hα : 0 ≤ α) : GoodCoefficient α (populationLine α) :=
  population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH
    (RHFrontier.Population.FFTMath.kernel_actual_norm hBRNorm) α hα

#print axioms population_line_of_norm
#print axioms source_first_population_line
#print axioms kernel_only_population_line
end RHFrontier.PopulationFFT.Standalone

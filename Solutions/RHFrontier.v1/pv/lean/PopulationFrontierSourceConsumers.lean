/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFrontierSourceFinal
import PopulationAffineConsumers
set_option autoImplicit false
noncomputable section
namespace RHFrontier.PopulationFFT.SourceConsumers
open RH080Next.Explicit IEANTN.CMSFunctional

/-- Actual changed-source norm output discharges the new numerical premise;
all pre-existing analytic source inputs remain explicit and unchanged. -/
theorem source_first_population_line
    (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (α : ℝ) (hα : 0 ≤ α) :
    GoodCoefficient α (RHFrontier.Population.populationLine α) :=
  RHFrontier.Population.population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH
    (SourceFinal.source_first_actual_norm hBRNorm) α hα

/-- Matched numerical-layer control: same witness, trace, Fourier estimates,
constants and analytic assumptions, with no new C-source execution provider. -/
theorem kernel_only_population_line
    (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (α : ℝ) (hα : 0 ≤ α) :
    GoodCoefficient α (RHFrontier.Population.populationLine α) :=
  RHFrontier.Population.population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH
    (RHFrontier.Population.FFTMath.kernel_actual_norm hBRNorm) α hα

/-- Complete best-of-curves consumer; retains the original frontier at every
parameter where the newly proved population line is weaker. -/
theorem source_first_updated_envelope
    (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (hUniform : BRFourierInput.v1.uniform_population_q1)
    (α : ℝ) (hα : 0 ≤ α) :
    GoodCoefficient α (RHFrontier.Population.updatedEnvelope α) :=
  RHFrontier.Population.updated_population_of_norm hBRNorm hBR hCMS hDigamma hCount hEta
    hMV hRH hUniform (SourceFinal.source_first_actual_norm hBRNorm) α hα

#print axioms source_first_population_line
#print axioms kernel_only_population_line
#print axioms source_first_updated_envelope
end RHFrontier.PopulationFFT.SourceConsumers

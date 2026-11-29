/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationFFTMath
import PopulationAffineConsumers
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace RHFrontier.Population
open RH080Next.Explicit IEANTN.CMSFunctional

/-! The new numerical provider here is kernel-only. It certifies the new trace
and actual Fourier integral but does not assert source-first PV of the changed
C program. The old comparison curves retain their original provider chains. -/
section Inputs
variable (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
include hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH

theorem kernel_population_line (α : ℝ) (hα : 0 ≤ α) :
    GoodCoefficient α (populationLine α) := by
  exact population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH
    (FFTMath.kernel_actual_norm hBRNorm) α hα

theorem kernel_density_one : GoodCoefficient 1 (20637 / 10000 : ℝ) := by
  simpa only [populationLine, show (9438 / 10000 : ℝ) + (11199 / 10000 : ℝ) * 1 =
    (20637 / 10000 : ℝ) by norm_num] using
      kernel_population_line hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH 1 (by norm_num)

theorem kernel_updated_envelope
    (hUniform : BRFourierInput.v1.uniform_population_q1) (α : ℝ) (hα : 0 ≤ α) :
    GoodCoefficient α (updatedEnvelope α) := by
  exact updated_population_of_norm hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH
    hUniform (FFTMath.kernel_actual_norm hBRNorm) α hα

end Inputs
#print axioms kernel_population_line
#print axioms kernel_density_one
#print axioms kernel_updated_envelope
end RHFrontier.Population

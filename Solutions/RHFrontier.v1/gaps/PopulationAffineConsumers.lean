/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationAffineFacts
import ExplicitCMSKernelConsumers
import PopulationEnvelopeConsumers
import PopulationFrontierComparison
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.Population
open RH080Next.Explicit IEANTN.CMSFunctional

/-- Ceiling at six decimal places of the changed C norm output. The actual
source-linked norm provider is a separate required argument below. -/
def normCap : ℝ := 1681335 / 1000000

def populationLine (α : ℝ) : ℝ := 9438 / 10000 + (11199 / 10000) * α

def oldEnvelope (α : ℝ) : ℝ := min (RH080Next.PopulationEnvelope.w4 α)
  (min (RH080Next.PopulationEnvelope.sparse α) (RH080Next.PopulationEnvelope.flat α))

def updatedEnvelope (α : ℝ) : ℝ := min (oldEnvelope α) (populationLine α)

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

theorem line_lt_old_iff (α : ℝ) :
    populationLine α < oldEnvelope α ↔
      (92738255 / 385757839 : ℝ) < α ∧ α < (5436 / 1597 : ℝ) := by
  unfold oldEnvelope
  constructor
  · intro h
    have hw := h.trans_le (min_le_left _ _)
    have hf := h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [oldEnvelope, populationLine, RH080Next.PopulationEnvelope.w4] at hw
    dsimp [oldEnvelope, populationLine, RH080Next.PopulationEnvelope.flat] at hf
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    apply lt_min
    · dsimp [populationLine, RH080Next.PopulationEnvelope.w4]
      linarith
    · apply lt_min
      · dsimp [populationLine, RH080Next.PopulationEnvelope.sparse]
        nlinarith
      · dsimp [populationLine, RH080Next.PopulationEnvelope.flat]
        linarith

theorem updated_strict_on_interval (α : ℝ)
    (hlo : (92738255 / 385757839 : ℝ) < α) (hhi : α < (5436 / 1597 : ℝ)) :
    updatedEnvelope α < oldEnvelope α := by
  exact (min_le_right _ _).trans_lt ((line_lt_old_iff α).mpr ⟨hlo, hhi⟩)

theorem line_lt_octic_leading (α : ℝ) (hα : 0 ≤ α) :
    populationLine α < RH080Next.Primal.previousOcticPopulationLine α := by
  dsimp [populationLine, RH080Next.Primal.previousOcticPopulationLine]
  nlinarith

theorem comparison_at_one : populationLine 1 = (20637 / 10000 : ℝ) ∧
    oldEnvelope 1 = (421527 / 200000 : ℝ) ∧ populationLine 1 < oldEnvelope 1 := by
  norm_num [populationLine, oldEnvelope, RH080Next.PopulationEnvelope.w4,
    RH080Next.PopulationEnvelope.sparse, RH080Next.PopulationEnvelope.flat]

theorem old_better_at_tenth : oldEnvelope (1 / 10) < populationLine (1 / 10) := by
  norm_num [populationLine, oldEnvelope, RH080Next.PopulationEnvelope.w4,
    RH080Next.PopulationEnvelope.sparse, RH080Next.PopulationEnvelope.flat]

theorem old_better_at_ten : oldEnvelope 10 < populationLine 10 := by
  norm_num [populationLine, oldEnvelope, RH080Next.PopulationEnvelope.w4,
    RH080Next.PopulationEnvelope.sparse, RH080Next.PopulationEnvelope.flat]

section UpdatedEnvelope
variable (hBRNorm : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hCount : SourceCMSZeroCounting) (hEta : SourceDLMFRealEtaIntegral)
    (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (hUniform : BRFourierInput.v1.uniform_population_q1)
include hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH hUniform

/-- Updated best-of-proved-curves envelope. It retains the complete old
frontier wherever the new population line is weaker. The changed Fourier
norm is an explicit pending provider argument, not an unproved new premise
silently installed into the network. -/
theorem updated_population_of_norm
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum Data.affineNodes 80) u|) ≤ normCap)
    (α : ℝ) (hα : 0 ≤ α) : GoodCoefficient α (updatedEnvelope α) := by
  have hOld := RH080Next.PopulationEnvelope.source_three_curve
    hBRNorm hBR hCMS hDigamma hCount hEta hMV hRH hUniform α hα
  have hNew := population_line_of_norm hBR hCMS hDigamma hCount hEta hMV hRH hNorm α hα
  exact RH080Next.PopulationEnvelope.good_min hOld hNew

end UpdatedEnvelope

#print axioms population_line_of_norm
#print axioms line_lt_old_iff
#print axioms updated_strict_on_interval
#print axioms line_lt_octic_leading
#print axioms comparison_at_one
#print axioms old_better_at_tenth
#print axioms old_better_at_ten
#print axioms updated_population_of_norm
end RHFrontier.Population

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationCanonicalNorm
import PopulationFrontierStandaloneConsumer
import CMSPopulationFunctionalSource
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import IEANTN.Nodes.RHWeightedPopulation.v3.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Filter IEANTN.CMSFunctional
namespace RHWeightedPopulation.v3

theorem challenge_population_curve
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hNorm : PopulationFourierNorm.v1.l1_bound)
    (hRH : RiemannHypothesis) : population_curve := by
  intro α hα
  unfold PopulationFourierNorm.v1.l1_bound at hNorm
  rw [RHFrontier.Population.Canonical.affine_nodes_alias] at hNorm
  exact RHFrontier.PopulationFFT.Standalone.population_line_of_norm
    hStrip hGW hDigamma hCount hEta hMV hRH hNorm α hα

private theorem good_min {α c d : ℝ} (hc : GoodCoefficient α c)
    (hd : GoodCoefficient α d) : GoodCoefficient α (min c d) := by
  rcases le_total c d with h | h
  · simpa only [min_eq_left h] using hc
  · simpa only [min_eq_right h] using hd

theorem challenge_density_one (h : population_curve) : density_one := by
  have hg := h 1 (by norm_num)
  norm_num [populationLine] at hg
  exact hg

theorem challenge_population_count (h : population_curve) : population_count := by
  intro α hα
  exact RHOnePrime.CMSFunctional.eventual_count_of_good (h α hα)

theorem challenge_legacy_three_frontier_curve
    (hOld : RHWeightedPopulation.v2.three_frontier_curve)
    (hNew : population_curve) : legacy_three_frontier_curve := by
  intro α hα
  exact good_min (hOld α hα) (hNew α hα)

theorem challenge_combined_frontier_curve
    (hOld : RHWeightedPopulation.v2.four_frontier_curve)
    (hGaussian : RHAsymptoticGaussian.v4.population_curve)
    (hNew : population_curve) : combined_frontier_curve := by
  intro α hα ε hε
  exact good_min (good_min (hOld α hα) (hGaussian α hα ε hε)) (hNew α hα)

theorem challenge_combined_frontier_count (h : combined_frontier_curve) :
    combined_frontier_count := by
  intro α hα ε hε
  exact RHOnePrime.CMSFunctional.eventual_count_of_good (h α hα ε hε)

theorem challenge_family_frontier_curve (hCombined : combined_frontier_curve)
    (hFamily : RHAnalyticFlatPopulation.v1.family_curve) : family_frontier_curve := by
  intro m hm δ hδ α hα ε hε
  exact good_min (hCombined α hα ε hε) (hFamily m hm α hα δ hδ)

theorem challenge_family_frontier_count (h : family_frontier_curve) :
    family_frontier_count := by
  intro m hm δ hδ α hα ε hε
  exact RHOnePrime.CMSFunctional.eventual_count_of_good (h m hm δ hδ α hα ε hε)

theorem challenge_strict_gain_domain : strict_gain_domain := by
  intro α ε hε
  simp only [combinedFrontier, min_lt_iff, lt_self_iff_false, false_or]
  unfold oldCombined RHWeightedPopulation.v2.fourFrontier
    RHWeightedPopulation.v2.threeFrontier RHWeightedPopulation.v1.frontier
  simp only [lt_min_iff]
  constructor
  · rintro ⟨⟨⟨hw, hs, hf⟩, h64⟩, hg⟩
    dsimp [populationLine, RHWeightedPopulation.v2.w4Line] at hw
    dsimp [populationLine, RHWeightedPopulation.v1.flatLine] at hf
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    dsimp [populationLine, RHWeightedPopulation.v2.w4Line,
      RHWeightedPopulation.v1.sparseLine, RHWeightedPopulation.v1.flatLine,
      RHAnalyticFlatPopulation.v1.flat64Width, gaussianLeading]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩ <;> nlinarith

theorem challenge_adaptive_frontier_curve
    (hOld : RHWeightedPopulation.v2.adaptive_frontier_curve)
    (hGaussian : RHAsymptoticGaussian.v4.population_curve)
    (hNew : population_curve) : adaptive_frontier_curve := by
  intro η hη ε hε
  filter_upwards [hOld η hη, eventually_ge_atTop (0 : ℝ)] with α hOldα hα
  exact good_min hOldα (good_min (hGaussian α hα ε hε) (hNew α hα))

theorem challenge_adaptive_frontier_count (h : adaptive_frontier_curve) :
    adaptive_frontier_count := by
  intro η hη ε hε
  filter_upwards [h η hη ε hε] with α hα
  exact RHOnePrime.CMSFunctional.eventual_count_of_good hα

/-- Closed actual-source composition through the new canonical supporting node. -/
theorem source_closed_population_curve
    (hNormIdentity : BRFourierInput.v1.norm_identity)
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RiemannHypothesis) : population_curve :=
  challenge_population_curve hStrip hGW hDigamma hEta hCount hMV
    (PopulationFourierNorm.v1.challenge_l1_bound hNormIdentity) hRH


theorem source_closed_population_count
    (hNormIdentity : BRFourierInput.v1.norm_identity)
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RiemannHypothesis) : population_count :=
  challenge_population_count (source_closed_population_curve
    hNormIdentity hStrip hGW hDigamma hEta hCount hMV hRH)

theorem source_closed_density_one
    (hNormIdentity : BRFourierInput.v1.norm_identity)
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RiemannHypothesis) : density_one :=
  challenge_density_one (source_closed_population_curve
    hNormIdentity hStrip hGW hDigamma hEta hCount hMV hRH)

end RHWeightedPopulation.v3

#print axioms RHWeightedPopulation.v3.challenge_population_curve
#print axioms RHWeightedPopulation.v3.challenge_density_one
#print axioms RHWeightedPopulation.v3.challenge_population_count
#print axioms RHWeightedPopulation.v3.challenge_legacy_three_frontier_curve
#print axioms RHWeightedPopulation.v3.challenge_combined_frontier_curve
#print axioms RHWeightedPopulation.v3.challenge_combined_frontier_count
#print axioms RHWeightedPopulation.v3.challenge_family_frontier_curve
#print axioms RHWeightedPopulation.v3.challenge_family_frontier_count
#print axioms RHWeightedPopulation.v3.challenge_strict_gain_domain
#print axioms RHWeightedPopulation.v3.challenge_adaptive_frontier_curve
#print axioms RHWeightedPopulation.v3.challenge_adaptive_frontier_count
#print axioms RHWeightedPopulation.v3.source_closed_population_curve


#print axioms RHWeightedPopulation.v3.source_closed_population_count
#print axioms RHWeightedPopulation.v3.source_closed_density_one

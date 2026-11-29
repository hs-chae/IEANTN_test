/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CanonicalBRNorm
import CanonicalDilatedFrontier
import PopulationCanonicalConsumers
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section

namespace RHFrontier.Network
section SixAnalyticInputs
variable (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hRH : RH.v1.hypothesis)
include hStrip hGW hDigamma hEta hCount hMV hRH

/-- Actual C norm/moment programs feed the same finite strict intervals with
six remaining analytic inputs, ordinary RH and the historical finite-gap input. -/
theorem source_dilated_slabs_six_inputs
    (hGap : CMSExplicitInputs.v1.historical_finite_gap) :
    RHFiniteAffineIntervals.v4.interval_08_full ∧
      RHFiniteAffineIntervals.v4.interval_074_full ∧
        RHFiniteAffineIntervals.v4.interval_075_full :=
  source_first_dilated_slabs hStrip hGW hDigamma hEta hCount hMV hGap
    BRFourierInput.v1.challenge_norm_identity hRH

theorem source_population_curve_six_inputs : RHWeightedPopulation.v3.population_curve :=
  RHWeightedPopulation.v3.source_closed_population_curve
    BRFourierInput.v1.challenge_norm_identity hStrip hGW hDigamma hEta hCount hMV hRH

theorem source_population_count_six_inputs : RHWeightedPopulation.v3.population_count :=
  RHWeightedPopulation.v3.source_closed_population_count
    BRFourierInput.v1.challenge_norm_identity hStrip hGW hDigamma hEta hCount hMV hRH

theorem source_density_one_six_inputs : RHWeightedPopulation.v3.density_one :=
  RHWeightedPopulation.v3.source_closed_density_one
    BRFourierInput.v1.challenge_norm_identity hStrip hGW hDigamma hEta hCount hMV hRH
end SixAnalyticInputs
end RHFrontier.Network

#print axioms BRFourierInput.v1.challenge_norm_identity
#print axioms RHFrontier.Network.source_dilated_slabs_six_inputs
#print axioms RHFrontier.Network.source_population_curve_six_inputs
#print axioms RHFrontier.Network.source_population_count_six_inputs
#print axioms RHFrontier.Network.source_density_one_six_inputs

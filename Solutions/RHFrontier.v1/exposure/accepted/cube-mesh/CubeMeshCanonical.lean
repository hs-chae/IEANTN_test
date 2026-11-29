/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.RHRealCubePrimes.v1.Conclusions
import CubeMeshEndpoint
import CubeFourRank
import OcticVerifiedEvolution

set_option autoImplicit false
noncomputable section
open Real

namespace RHRealCubePrimes.v1

theorem challenge_four_prime_iff (hOctic : PrimeInterval.v4.optimized_strict_family) :
    four_prime_iff := fun z hz => CubeWindow.four_iff hOctic hz

theorem challenge_mesh_density (hOctic : PrimeInterval.v4.optimized_strict_family) :
    mesh_density := fun z hz => CubeWindow.cubic_mesh_density hOctic hz

theorem challenge_fourth_successor (hFour : four_prime_iff) : fourth_successor := by
  intro z hz h7 n hn
  exact fourth_successor_of_count hn ((hFour z hz).mpr h7)

theorem actual_octic (hGreen : GreenSmooth.v1.formula) (hNicolas : Nicolas.v1.spectral_bound)
    (hBPT : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    PrimeInterval.v4.optimized_strict_family :=
  PrimeInterval.v4.challenge_optimized_strict_family hRH
    (PrimeKernelInputs.v3.challenge_octic_family_explicit_formula hGreen hNicolas)
    (PrimeKernelInputs.v4.challenge_optimized_family_zero_estimate hNicolas hBPT)

theorem closed_four_prime_iff (hGreen : GreenSmooth.v1.formula)
    (hNicolas : Nicolas.v1.spectral_bound) (hBPT : BPTOffOrdinate.v1.bound)
    (hRH : RH.v1.hypothesis) : four_prime_iff :=
  challenge_four_prime_iff (actual_octic hGreen hNicolas hBPT hRH)

theorem closed_mesh_density (hGreen : GreenSmooth.v1.formula)
    (hNicolas : Nicolas.v1.spectral_bound) (hBPT : BPTOffOrdinate.v1.bound)
    (hRH : RH.v1.hypothesis) : mesh_density :=
  challenge_mesh_density (actual_octic hGreen hNicolas hBPT hRH)

theorem closed_fourth_successor (hGreen : GreenSmooth.v1.formula)
    (hNicolas : Nicolas.v1.spectral_bound) (hBPT : BPTOffOrdinate.v1.bound)
    (hRH : RH.v1.hypothesis) : fourth_successor :=
  challenge_fourth_successor (closed_four_prime_iff hGreen hNicolas hBPT hRH)

end RHRealCubePrimes.v1

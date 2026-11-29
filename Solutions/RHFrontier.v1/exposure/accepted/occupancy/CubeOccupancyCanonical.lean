/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.RHCubeOccupancy.v1.Conclusions
import IEANTN.Nodes.CMSExplicitInputs.v1.Conclusions
import CubeOccupancyEndpoint
import BRNormPoisson
import ExplicitCMSZeroKernel

set_option autoImplicit false
noncomputable section
open Real
namespace RHCubeOccupancy.v1

theorem actual_history (h : CMSExplicitInputs.v1.historical_finite_gap) :
    CubeOccupancy.HistoricalGap := by
  intro i hlow hhigh
  have low : 11 ≤ Nat.nth Nat.Prime i := by exact_mod_cast hlow
  have high : Nat.nth Nat.Prime i ≤ 4 * 10 ^ 18 := by exact_mod_cast hhigh
  exact h i low high

theorem challenge_four_prime_profile
    (hStrip : CMSExplicitInputs.v1.strip_regularity)
    (hGW : CMSExplicitInputs.v1.guinand_weil)
    (hDigamma : CMSExplicitInputs.v1.digamma_integral)
    (hEta : CMSExplicitInputs.v1.real_eta_integral)
    (hCount : CMSExplicitInputs.v1.zero_counting)
    (hMV : CMSExplicitInputs.v1.montgomery_vaughan)
    (hHistory : CMSExplicitInputs.v1.historical_finite_gap)
    (hRH : RiemannHypothesis) : four_prime_profile := by
  intro lambda
  have result := CubeOccupancy.uniform_iff (actual_history hHistory)
    ⟨hStrip, hGW, hDigamma, RH080Next.Explicit.cms_zero_partial_summation_kernel,
      hCount, hEta, hMV⟩ RHFrontier.BRNorm.prove_BR_norm hRH lambda
  simpa only [uniformFour, CubeOccupancy.UniformThreshold, CubeOccupancy.Has,
    CubeOccupancy.aCube, CubeOccupancy.bCube, CubeOccupancy.gap] using result

end RHCubeOccupancy.v1

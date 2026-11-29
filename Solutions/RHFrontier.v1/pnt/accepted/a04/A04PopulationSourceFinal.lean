/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import A04SafeTransfer
import OcticVerifiedEvolution

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.A04.PopulationRepair

theorem actual_octic_tail
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    PrimeInterval.v4.optimized_strict_family := by
  exact PrimeInterval.v4.challenge_optimized_strict_family hRH
    (PrimeKernelInputs.v3.challenge_octic_family_explicit_formula hg hn)
    (PrimeKernelInputs.v4.challenge_optimized_family_zero_estimate hn hb)

theorem actual_safe_caps
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds) :
    RHFrontier.A04.SafeTransfer.SafeThetaBounds :=
  fun x hx hx' => actual_theta_caps hPsi hTable hx hx'

/-- Actual source-premise ray: two existing Buthe inputs, three original octic
analytic predicates and RH. No theta, integer-theta or historical-gap premise. -/
theorem source_full_family
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis) :
    ∀ c ∈ Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x →
      ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
        ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) :=
  RHFrontier.A04.SafeTransfer.full_family (actual_safe_caps hPsi hTable)
    (actual_octic_tail hg hn hb hRH)

theorem source_density_one
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis)
    {x : ℝ} (hx : (10 : ℝ) ^ 10 ≤ x) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) :=
  RHFrontier.A04.SafeTransfer.density_one (actual_safe_caps hPsi hTable)
    (actual_octic_tail hg hn hb hRH) hx

theorem source_shifted_sqrt
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (hg : GreenSmooth.v1.formula) (hn : Nicolas.v1.spectral_bound)
    (hb : BPTOffOrdinate.v1.bound) (hRH : RH.v1.hypothesis)
    {x : ℝ} (hx : (10 : ℝ) ^ 10 ≤ x) :
    sqrt x < ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x)).card : ℝ) :=
  RHFrontier.A04.SafeTransfer.shifted_sqrt (actual_safe_caps hPsi hTable)
    (actual_octic_tail hg hn hb hRH) hx

end RHFrontier.A04.PopulationRepair


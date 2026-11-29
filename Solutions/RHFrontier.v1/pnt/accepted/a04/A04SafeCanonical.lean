/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import A04PopulationSourceFinal
import IEANTN.Nodes.FiniteThetaSafe.v1.Conclusions
import IEANTN.Nodes.PrimePopulationFrontier.v4.Conclusions

/-- Exact source predicate bindings are completed by the unchanged published
psi and full Table1 inputs; the false printed theta input is absent. -/
theorem FiniteThetaSafe.v1.challenge_bounds
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds) :
    FiniteThetaSafe.v1.bounds :=
  RHFrontier.A04.PopulationRepair.actual_safe_caps hPsi hTable

/-- Both supporting nodes are genuinely consumed; no source bound is silently
reintroduced as a new hidden premise. -/
theorem PrimePopulationFrontier.v4.challenge_full_family_1e10
    (safe : FiniteThetaSafe.v1.bounds) (tail : PrimeInterval.v4.optimized_strict_family) :
    PrimePopulationFrontier.v4.full_family_1e10 :=
  RHFrontier.A04.SafeTransfer.full_family safe tail

theorem PrimePopulationFrontier.v4.challenge_density_one_1e10
    (safe : FiniteThetaSafe.v1.bounds) (tail : PrimeInterval.v4.optimized_strict_family) :
    PrimePopulationFrontier.v4.density_one_1e10 :=
  fun x hx => RHFrontier.A04.SafeTransfer.density_one safe tail hx

theorem PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10
    (safe : FiniteThetaSafe.v1.bounds) (tail : PrimeInterval.v4.optimized_strict_family) :
    PrimePopulationFrontier.v4.shifted_sqrt_1e10 :=
  fun x hx => RHFrontier.A04.SafeTransfer.shifted_sqrt safe tail hx

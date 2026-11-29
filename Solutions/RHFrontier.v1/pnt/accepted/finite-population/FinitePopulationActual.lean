/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import A04SignedTheta
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.FiniteThetaSafe.v1.Conclusions
import FinitePopulationCompare

noncomputable section
namespace RHFrontier.FinitePopulationLocal
open Real

/-- Actual named, published psi/Table1 inputs produce the safe theta node.
No false all-real1.95 input, unproved integer restriction or RH is a premise. -/
theorem safe_from_sources
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds) :
    FiniteThetaSafe.v1.bounds := by
  intro x hx hxhi
  have hData : SignedTheta.table1 = Buthe.v1.table_1 := by
    norm_num [SignedTheta.table1, Buthe.v1.table_1]
  have hT : SignedTheta.Table1 := by
    simpa only [SignedTheta.Table1, Buthe.v1.table_1_interval_bounds, hData] using hTable
  have cap := SignedTheta.cap_global hPsi hT hx hxhi
  norm_num at cap ⊢
  exact cap

/-- The new finite population theorem genuinely consumes the supporting node. -/
theorem from_node (safe : FiniteThetaSafe.v1.bounds) {x : ℝ}
    (hx : (10 : ℝ)^10 ≤ x) (hxhi : x ≤ (10 : ℝ)^18) :
    sqrt x < ((RH080.Estimates.openPrimes x (endpoint x)).card : ℝ) := by
  change SafeTheta at safe
  exact strict_sqrt_count safe hx hxhi

/-- Complete no-RH source-to-observable path; historical numerical inputs remain
explicit literature premises, rather than newly verified C computations. -/
theorem actual_count
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hxhi : x ≤ (10 : ℝ)^18) :
    sqrt x < ((RH080.Estimates.openPrimes x (endpoint x)).card : ℝ) := by
  exact from_node (safe_from_sources hPsi hTable) hx hxhi

end RHFrontier.FinitePopulationLocal

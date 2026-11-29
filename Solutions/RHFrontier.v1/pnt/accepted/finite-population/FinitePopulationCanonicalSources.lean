/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import A04SafeCanonical
import FinitePopulationCanonical

/-- Complete canonical source-node composition. RH and the analytic tail are
not hypotheses of this finite theorem. -/
theorem RHFrontier.FinitePopulationLocal.actual_node
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds) :
    PrimePopulationFrontier.v4.finite_sqrt_1e18 :=
  PrimePopulationFrontier.v4.challenge_finite_sqrt_1e18
    (FiniteThetaSafe.v1.challenge_bounds hPsi hTable)

#print axioms RHFrontier.FinitePopulationLocal.actual_node
open Lean Elab Command in
run_cmd do
  let root := `RHFrontier.FinitePopulationLocal.actual_node
  let env ← getEnv
  let some (.thmInfo info) := env.find? root | throwError "Missing actual finite node"
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
    throwError "Unaccepted finite canonical axiom {axioms}"
  for needed in #[`FiniteThetaSafe.v1.challenge_bounds,
      `PrimePopulationFrontier.v4.challenge_finite_sqrt_1e18] do
    unless info.value.getUsedConstants.contains needed do
      throwError "Missing finite source-node composition edge {needed}"
  logInfo "FINITE1885_CANONICAL_SOURCE_NODE_COMPOSITION_PASS root1 edges2 no-RH-premise"

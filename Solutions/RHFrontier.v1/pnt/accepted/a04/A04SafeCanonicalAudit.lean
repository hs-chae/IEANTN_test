/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import A04SafeActualConsumers
import Lean

open Lean Elab Command
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
private def body? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none
private partial def a04SafeNodeClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then a04SafeNodeClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | none => a04SafeNodeClosure env rest visited
      | some info =>
        let children := info.type.getUsedConstants.toList ++
          ((body? info).map (fun value => value.getUsedConstants.toList)).getD []
        a04SafeNodeClosure env (children ++ rest) visited
run_cmd do
  let env ← getEnv
  let roots := #[`FiniteThetaSafe.v1.challenge_bounds,
    `PrimePopulationFrontier.v4.challenge_full_family_1e10,
    `PrimePopulationFrontier.v4.challenge_density_one_1e10,
    `PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10,
    `RHFrontier.A04.Canonical.actual_theta,
    `RHFrontier.A04.Canonical.actual_full_family,
    `RHFrontier.A04.Canonical.actual_density_one,
    `RHFrontier.A04.Canonical.actual_shifted_sqrt]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Unapproved canonical root axiom {root}: {axioms}"
    logInfo m!"A04_CANONICAL_ROOT {root}: {axioms}"
    let used := a04SafeNodeClosure env [root]
    for forbidden in #[`Buthe.v1.theorem_2_theta, `Buthe.v1.theorem_2_theta_lower,
        `SignedTheta.ButheTheta, `RHFrontier.PNT.IntegerThetaUpper,
        `RHFrontier.PNT.RealThetaUpperSlack,
        `RHFrontier.PNT.integer_theta_upper_slack,
        `RHFrontier.PNT.population_exp10_finite,
        `RHFrontier.PNT.population_exp10_full,
        `RH080Next.FiniteGap.HistoricalFiniteGap,
        `PrimePopulationFrontier.v3.shifted_sqrt153] do
      if used.contains forbidden then throwError "Forbidden false/integer/history/old153 edge {root}->{forbidden}"
  for root in roots[1:4] do
    let used := a04SafeNodeClosure env [root]
    for hidden in #[`SignedTheta.cap_global, `Buthe.v1.theorem_2_psi,
        `Buthe.v1.table_1_interval_bounds] do
      if used.contains hidden then throwError "Generic node consumer bypassed safe support {root}->{hidden}"
  for (root, needed) in #[
      (`FiniteThetaSafe.v1.challenge_bounds, `RHFrontier.A04.PopulationRepair.actual_safe_caps),
      (`FiniteThetaSafe.v1.challenge_bounds, `RHFrontier.A04.PopulationRepair.actual_theta_caps),
      (`FiniteThetaSafe.v1.challenge_bounds, `SignedTheta.cap_global),
      (`PrimePopulationFrontier.v4.challenge_full_family_1e10, `FiniteThetaSafe.v1.bounds),
      (`PrimePopulationFrontier.v4.challenge_density_one_1e10, `FiniteThetaSafe.v1.bounds),
      (`PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10, `FiniteThetaSafe.v1.bounds),
      (`PrimePopulationFrontier.v4.challenge_full_family_1e10, `RHFrontier.A04.SafeTransfer.full_family),
      (`PrimePopulationFrontier.v4.challenge_density_one_1e10, `RHFrontier.A04.SafeTransfer.density_one),
      (`PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10, `RHFrontier.A04.SafeTransfer.shifted_sqrt),
      (`RHFrontier.A04.Canonical.actual_theta, `FiniteThetaSafe.v1.challenge_bounds),
      (`RHFrontier.A04.Canonical.actual_full_family, `PrimePopulationFrontier.v4.challenge_full_family_1e10),
      (`RHFrontier.A04.Canonical.actual_full_family, `RHFrontier.A04.Canonical.actual_theta),
      (`RHFrontier.A04.Canonical.actual_full_family, `RHFrontier.A04.PopulationRepair.actual_octic_tail),
      (`RHFrontier.A04.Canonical.actual_density_one, `PrimePopulationFrontier.v4.challenge_density_one_1e10),
      (`RHFrontier.A04.Canonical.actual_density_one, `RHFrontier.A04.Canonical.actual_theta),
      (`RHFrontier.A04.Canonical.actual_density_one, `RHFrontier.A04.PopulationRepair.actual_octic_tail),
      (`RHFrontier.A04.Canonical.actual_shifted_sqrt, `PrimePopulationFrontier.v4.challenge_shifted_sqrt_1e10),
      (`RHFrontier.A04.Canonical.actual_shifted_sqrt, `RHFrontier.A04.Canonical.actual_theta),
      (`RHFrontier.A04.Canonical.actual_shifted_sqrt, `RHFrontier.A04.PopulationRepair.actual_octic_tail)] do
    unless (a04SafeNodeClosure env [root]).contains needed do
      throwError "Missing actual canonical support edge {root}->{needed}"
    logInfo m!"A04_CANONICAL_EDGE {root}->{needed}"
  logInfo "A04_CANONICAL_AUDIT_PASS roots8 required_edges19 forbidden_each10 safe_node_consumed"

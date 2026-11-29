/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FinitePopulationActual
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
open Lean Elab Command

private def declarationValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | _ => none

private partial def finiteCountDependencyClosure (env : Environment) (queue : List Name)
    (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | n::rest =>
    if seen.contains n then finiteCountDependencyClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => finiteCountDependencyClosure env rest seen
      | some info =>
        let values := (declarationValue? info).map Expr.getUsedConstants |>.getD {}
        finiteCountDependencyClosure env (info.type.getUsedConstants.toList ++ values.toList ++ rest) seen

private partial def usedArguments : Expr → List (String × Bool)
  | .lam n _ body _ => (n.toString, body.hasLooseBVar 0) :: usedArguments body
  | .mdata _ body => usedArguments body
  | _ => []

run_cmd do
  let env ← getEnv
  let roots := #[`RHFrontier.FinitePopulationLocal.scalar_margin,
    `RHFrontier.FinitePopulationLocal.geometry,
    `RHFrontier.FinitePopulationLocal.strict_sqrt_count,
    `RHFrontier.FinitePopulationLocal.shorter_than_shifted,
    `RHFrontier.FinitePopulationLocal.safe_from_sources,
    `RHFrontier.FinitePopulationLocal.from_node,
    `RHFrontier.FinitePopulationLocal.actual_count]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing finite count root {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Nonstandard finite count axiom {root}: {axioms}"
    logInfo m!"FINITE_POPULATION_STD3 {root}"
  let all := finiteCountDependencyClosure env [`RHFrontier.FinitePopulationLocal.actual_count]
  for needed in #[`RHFrontier.FinitePopulationLocal.from_node,
      `RHFrontier.FinitePopulationLocal.safe_from_sources,
      `RHFrontier.FinitePopulationLocal.strict_sqrt_count,
      `SignedTheta.cap_global, `FiniteThetaSafe.v1.bounds,
      `Buthe.v1.theorem_2_psi, `Buthe.v1.table_1_interval_bounds,
      `RH080.Estimates.theta_sub_le_open_count] do
    unless all.contains needed do throwError "Missing actual finite count edge {needed}"
    logInfo m!"FINITE_POPULATION_EDGE {needed}"
  for forbidden in #[`Buthe.v1.theorem_2_theta,
      `RH080.Estimates.ButheTheta1617, `RHFrontier.PNT.IntegerThetaUpper,
      `ButheIntegerInput.v1.theta_upper_integer, `RH.v1.hypothesis,
      `RiemannHypothesis, `PrimeInterval.v4.optimized_strict_family,
      `Lean.ofReduceBool, `Lean.trustCompiler, `sorryAx] do
    if all.contains forbidden then throwError "Unexpected finite count dependency {forbidden}"
  for (root, params) in [
      (`RHFrontier.FinitePopulationLocal.actual_count, ["hPsi", "hTable"]),
      (`RHFrontier.FinitePopulationLocal.safe_from_sources, ["hPsi", "hTable"]),
      (`RHFrontier.FinitePopulationLocal.from_node, ["safe"]),
      (`RHFrontier.FinitePopulationLocal.strict_sqrt_count, ["h"])] do
    let some (.thmInfo info) := env.find? root | throwError "Missing finite count theorem {root}"
    for param in params do
      unless (usedArguments info.value).any (fun r => r.1==param && r.2) do
        throwError "Unused finite count input {root}:{param}"
  logInfo "FINITE_POPULATION_AUDIT_PASS roots7 provider_edges8 used_inputs6 no_RH_no_false_or_integer_theta"

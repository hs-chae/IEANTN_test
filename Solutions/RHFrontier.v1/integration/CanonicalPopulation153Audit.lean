/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalPopulation153
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
open Lean Elab Command

private def declarationValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | _ => none

private partial def typeAndValueClosure (env : Environment) (queue : List Name)
    (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | name::rest =>
    if seen.contains name then typeAndValueClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => typeAndValueClosure env rest seen
      | some info =>
        let types := info.type.getUsedConstants.toList
        let values := (declarationValue? info).map Expr.getUsedConstants |>.getD {}
        typeAndValueClosure env (types ++ values.toList ++ rest) seen

private partial def usedArguments : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: usedArguments body
  | .mdata _ body => usedArguments body
  | _ => []

run_cmd do
  let env ← getEnv
  let roots := #[`FinitePopulationAnchor.v1.challenge_finite153,
    `PrimePopulationFrontier.v3.challenge_shifted_sqrt153,
    `RHPrimeIndexFrontier.v3.challenge_shifted_block153,
    `RHPrimeIndexFrontier.v3.challenge_growing_rank153,
    `RHFrontier.Population153.actual_shifted153,
    `RHFrontier.Population153.actual_block153,
    `RHFrontier.Population153.actual_growing153]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing153 theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Nonstandard153 axiom {root}: {axioms}"
    logInfo m!"POP153_STD3 {root}"
  let finite := typeAndValueClosure env [`FinitePopulationAnchor.v1.challenge_finite153]
  unless finite.contains `RankBlock.small_from_153 do throwError "Original finite certificate absent"
  for forbidden in #[`Buthe.v1.theorem_2_theta,`Buthe.v1.theorem_2_theta_lower,
      `RHFrontier.PNT.IntegerThetaUpper,`PrimeInterval.v4.optimized_strict_family,
      `RiemannHypothesis,`Lean.ofReduceBool,`Lean.trustCompiler,`sorryAx] do
    if finite.contains forbidden then throwError "Finite anchor acquired premise {forbidden}"
  for argument in ["finite","late"] do
    let some (.thmInfo info) := env.find? `PrimePopulationFrontier.v3.challenge_shifted_sqrt153
      | throwError "Missing153 propagation"
    unless (usedArguments info.value).any (fun row => row.1==argument && row.2) do
      throwError "Unused153 supporting input {argument}"
  for root in roots[4:] do
    let closure := typeAndValueClosure env [root]
    for needed in #[`FinitePopulationAnchor.v1.challenge_finite153,
        `PrimePopulationFrontier.v3.challenge_shifted_sqrt153,
        `RHFrontier.C23Independent.source_free_finite,
        `RankBlock.small_from_153,
        `RHFrontier.PNT.IntegerRepair.shifted_sqrt] do
      unless closure.contains needed do throwError "Missing153 provider edge {root}->{needed}"
      logInfo m!"POP153_EDGE {root}->{needed}"
    for forbidden in #[`Buthe.v1.theorem_2_theta,`RH080.Estimates.ButheTheta1617,
        `Lean.ofReduceBool,`Lean.trustCompiler,`sorryAx] do
      if closure.contains forbidden then throwError "Excluded153 dependency {root}->{forbidden}"
  logInfo "POP153_CANONICAL_AUDIT_PASS roots=7 used_graph_arguments=2 actual_provider_edges=15 finite_unconditional integer_theta_still_unproved_input"

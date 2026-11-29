/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationCanonicalConsumers
import Lean
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean Elab Command
private def proofValue? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none
private partial def valueClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name::rest =>
    if visited.contains name then valueClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | some info => match proofValue? info with
        | some value => valueClosure env (value.getUsedConstants.toList ++ rest) visited
        | none => valueClosure env rest visited
      | none => valueClosure env rest visited
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString,body.hasLooseBVar 0)::leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`PopulationFourierNorm.v1.challenge_l1_bound,
    `RHFrontier.Population.Canonical.encoded_alias,
    `RHFrontier.Population.Canonical.affine_nodes_alias,
    `RHWeightedPopulation.v3.challenge_population_curve,
    `RHWeightedPopulation.v3.challenge_density_one,
    `RHWeightedPopulation.v3.challenge_population_count,
    `RHWeightedPopulation.v3.challenge_legacy_three_frontier_curve,
    `RHWeightedPopulation.v3.challenge_combined_frontier_curve,
    `RHWeightedPopulation.v3.challenge_combined_frontier_count,
    `RHWeightedPopulation.v3.challenge_family_frontier_curve,
    `RHWeightedPopulation.v3.challenge_family_frontier_count,
    `RHWeightedPopulation.v3.challenge_strict_gain_domain,
    `RHWeightedPopulation.v3.challenge_adaptive_frontier_curve,
    `RHWeightedPopulation.v3.challenge_adaptive_frontier_count,
    `RHWeightedPopulation.v3.source_closed_population_curve,
    `RHWeightedPopulation.v3.source_closed_population_count,
    `RHWeightedPopulation.v3.source_closed_density_one]
  for root in roots do
    unless env.contains root do throwError "Missing canonical root {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Forbidden canonical axiom {root}: {axioms}"
    logInfo m!"CANONICAL_AXIOMS {root}: {axioms}"
  let edges := #[(`PopulationFourierNorm.v1.challenge_l1_bound, `RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm),
    (`PopulationFourierNorm.v1.challenge_l1_bound, `RHFrontier.Population.Canonical.affine_nodes_alias),
    (`RHWeightedPopulation.v3.challenge_population_curve, `RHFrontier.PopulationFFT.Standalone.population_line_of_norm),
    (`RHWeightedPopulation.v3.source_closed_population_curve, `PopulationFourierNorm.v1.challenge_l1_bound),
    (`RHWeightedPopulation.v3.source_closed_population_curve, `RHWeightedPopulation.v3.challenge_population_curve),
    (`RHWeightedPopulation.v3.source_closed_population_count, `RHWeightedPopulation.v3.source_closed_population_curve),
    (`RHWeightedPopulation.v3.source_closed_population_count, `RHWeightedPopulation.v3.challenge_population_count),
    (`RHWeightedPopulation.v3.source_closed_density_one, `RHWeightedPopulation.v3.source_closed_population_curve)]
  for (parent, child) in edges do
    let some info := env.find? parent | throwError "Missing parent {parent}"
    let some value := proofValue? info | throwError "Missing body {parent}"
    unless value.getUsedConstants.contains child do throwError "Missing proof edge {parent}->{child}"
    logInfo m!"CANONICAL_EDGE {parent}->{child}"
  let closure := valueClosure env [`RHWeightedPopulation.v3.source_closed_population_count]
  for item in #[`RHFrontier.PopulationFFT3RecursivePV.actual_source_syntax,
    `RHFrontier.PopulationFFT.InputSource.actual_encoded_node_correct,
    `RHFrontier.PopulationFFT.Source3.convert_bound_total,
    `RHFrontier.PopulationFFT.AnswerSourceBridge.source_answer_total,
    `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.actual_result,
    `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.result_value_eq,
    `RHFrontier.PopulationFFT.Certificate.accepted,
    `RHFrontier.PopulationFFT.SourceFinal.norm_answer_checked] do
    unless closure.contains item do throwError "Missing actual source component {item}"
  let checks := #[(
    `RHWeightedPopulation.v3.challenge_population_curve, "hNorm"),
    (`RHWeightedPopulation.v3.challenge_combined_frontier_curve, "hNew"),
    (`RHWeightedPopulation.v3.challenge_combined_frontier_curve, "hOld"),
    (`RHWeightedPopulation.v3.challenge_combined_frontier_curve, "hGaussian")]
  for (root, argument) in checks do
    let some info := env.find? root | throwError "Missing consumer {root}"
    let some value := proofValue? info | throwError "Missing consumer body {root}"
    unless (leadingUses value).any (fun x => x.1 == argument && x.2) do
      throwError "Supporting premise {argument} not consumed by {root}"
  logInfo "CANONICAL_POPULATION_TRUST_AUDIT_PASS roots=17 edges=8 source-norm-node-curve-actual-count no-native no-sorry"

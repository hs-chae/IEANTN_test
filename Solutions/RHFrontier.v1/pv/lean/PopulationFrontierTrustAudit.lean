/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFrontierSourceConsumers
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
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let roots := #[
    `RHFrontier.PopulationFFT3RecursivePV.actual_source_syntax,
    `RHFrontier.PopulationFFT.InputSource.actual_encoded_node_correct,
    `RHFrontier.PopulationFFT.Source3.convert_bound_total,
    `RHFrontier.PopulationFFT.AnswerSourceBridge.source_answer_total,
    `RHFrontier.PopulationFFT.Full.RHFrontier.PopulationFFT.Template.source_bundle,
    `RHFrontier.PopulationFFT.Certificate.accepted,
    `RHFrontier.PopulationFFT.SourceFinal.norm_answer_checked,
    `RHFrontier.PopulationFFT.SourceFinal.actual_source_result,
    `RHFrontier.PopulationFFT.SourceFinal.source_output_periodic_norm,
    `RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm,
    `RHFrontier.PopulationFFT.SourceConsumers.source_first_population_line,
    `RHFrontier.PopulationFFT.SourceConsumers.kernel_only_population_line,
    `RHFrontier.PopulationFFT.SourceConsumers.source_first_updated_envelope]
  for root in roots do
    unless env.contains root do throwError "Missing actual accepted root {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Forbidden transitive axiom {root}: {axioms}"
    logInfo m!"POPULATION_AXIOMS {root}: {axioms}"
  let edges := #[
    (`RHFrontier.PopulationFFT.SourceFinal.actual_source_result,
      `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.actual_result),
    (`RHFrontier.PopulationFFT.SourceFinal.source_output_periodic_norm,
      `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.result_value_eq),
    (`RHFrontier.PopulationFFT.SourceFinal.source_output_periodic_norm,
      `RHFrontier.Population.FFTMath.kernel_periodic_norm),
    (`RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm,
      `RHFrontier.PopulationFFT.SourceFinal.actual_source_result),
    (`RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm,
      `RHFrontier.PopulationFFT.SourceFinal.source_output_periodic_norm),
    (`RHFrontier.PopulationFFT.SourceConsumers.source_first_population_line,
      `RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm),
    (`RHFrontier.PopulationFFT.SourceConsumers.source_first_population_line,
      `RHFrontier.Population.population_line_of_norm),
    (`RHFrontier.PopulationFFT.SourceConsumers.source_first_updated_envelope,
      `RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm),
    (`RHFrontier.PopulationFFT.SourceConsumers.source_first_updated_envelope,
      `RHFrontier.Population.updated_population_of_norm)]
  for (parent,child) in edges do
    let some info := env.find? parent | throwError "Missing proof parent {parent}"
    let some value := proofValue? info | throwError "Missing proof body {parent}"
    unless value.getUsedConstants.contains child do
      throwError "Missing actual proof edge {parent}->{child}"
    logInfo m!"POPULATION_EDGE {parent}->{child}"
  let sourceClosure := valueClosure env [
    `RHFrontier.PopulationFFT.SourceConsumers.source_first_population_line]
  let controlClosure := valueClosure env [
    `RHFrontier.PopulationFFT.SourceConsumers.kernel_only_population_line]
  let required := #[
    `RHFrontier.PopulationFFT3RecursivePV.actual_source_syntax,
    `RHFrontier.PopulationFFT.InputSource.actual_encoded_node_correct,
    `RHFrontier.PopulationFFT.Source3.convert_bound_total,
    `RHFrontier.PopulationFFT.AnswerSourceBridge.source_answer_total,
    `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.actual_result,
    `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.result_value_eq,
    `RHFrontier.PopulationFFT.Certificate.accepted,
    `RHFrontier.PopulationFFT.SourceFinal.norm_answer_checked,
    `RHFrontier.Population.FFTMath.kernel_periodic_norm]
  for item in required do
    unless sourceClosure.contains item do throwError "Source proof component absent {item}"
  for item in #[
      `RHFrontier.PopulationFFT3RecursivePV.actual_source_syntax,
      `RHFrontier.PopulationFFT.InputSource.actual_encoded_node_correct,
      `RHFrontier.PopulationFFT.Source3.convert_bound_total,
      `RHFrontier.PopulationFFT.Full.RH080Next.FFTPV.SourceOutput.actual_result,
      `RHFrontier.PopulationFFT.SourceFinal.actual_source_result] do
    if controlClosure.contains item then throwError "C provider in kernel-only population control {item}"
  let some info := env.find? `RHFrontier.PopulationFFT.SourceFinal.source_output_periodic_norm |
    throwError "Missing source-output transport"
  let some value := proofValue? info | throwError "Missing source-output proof body"
  unless (leadingUses value).any (fun item => item.1=="actual" && item.2) do
    throwError "Actual source execution premise not consumed"
  logInfo "POPULATION_TRUST_AUDIT_PASS roots=13 edges=9 actual-new-source-main-word-integral-ANT no-native no-sorry matched-kernel-control"

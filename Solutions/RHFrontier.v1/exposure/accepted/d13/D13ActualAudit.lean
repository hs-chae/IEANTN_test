/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent review
-/
import D13ActualConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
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
run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let roots := #[
    `RHFrontier.IndependentD13.actual_old_caps,
    `RHFrontier.IndependentD13.actual_historical,
    `RHFrontier.IndependentD13.actual_inputs,
    `RHFrontier.IndependentD13.source_080_exp192,
    `RHFrontier.IndependentD13.source_079722_exp180,
    `RHFrontier.IndependentD13.source_0798_exp183,
    `RHFrontier.IndependentD13.source_0801_exp196,
    `RHFrontier.IndependentD13.source_strict_count_080]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Unapproved transitive axiom {root}: {axioms}"
    logInfo m!"D13_PROVIDER_AXIOMS {root}: {axioms}"
  for root in roots[3:] do
    let closure := valueClosure env [root]
    for needed in #[`RHFrontier.IndependentD13.actual_old_caps,
        `RH080Next.ExplicitProfiles.fap_source_finite_caps,
        `RH080Next.FapPV.actual_source_scalar_output,
        `RH080Next.FapPV.actual_source_syntax,
        `RH080Next.FapPV.actual_main_output,
        `RHFrontier.FapMomentPV.source_output_qspec,
        `RHFrontier.FapMomentPV.actual_source_main_result] do
      unless closure.contains needed do throwError "Provider edge missing {root}->{needed}"
      logInfo m!"D13_PROVIDER_EDGE {root}->{needed}"
  for root in roots[3:7] do
    let closure := valueClosure env [root]
    unless closure.contains `RHFrontier.IndependentD13.actual_historical do
      throwError "Historical adapter absent {root}"
    logInfo m!"D13_HISTORICAL_EDGE {root}"
  for root in roots[3:] do
    let closure := valueClosure env [root]
    for needed in #[`RHFrontier.D13SourceSamples.sample_error_real,
        `RHFrontier.D13SourceSamples.source_sample_error,
        `RHFrontier.D13SourceSamples.actual_samples,
        `RHFrontier.D13SourceSamples.source_word_eq,
        `RHFrontier.FapSourceBuffer.actual_source_projection,
        `RHFrontier.FapSourceBuffer.actual_live_buffer] do
      unless closure.contains needed do throwError "C FFT buffer/error provider absent {root}->{needed}"
      logInfo m!"D13_BUFFER_EDGE {root}->{needed}"
    if closure.contains `FixedFap.sample_error_real then
      throwError "Old direct kernel-only sample enclosure is still used by the final consumer"
  logInfo "D13_PUBLIC_SOURCE_REFINEMENT_PASS roots=8 old_C_moment_edges=35 historical_edges=4 live_buffer_edges=30 no-old-sample-fallback"

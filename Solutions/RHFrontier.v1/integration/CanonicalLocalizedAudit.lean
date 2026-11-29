/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalLocalizedMoment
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
  let roots := #[
    `FapSignedLogMoment.v3.challenge_signed_log_cap,
    `RHFrontier.LocalizedNetwork.actual_inputs,
    `RHFiniteAffineIntervals.v5.challenge_interval_08_full,
    `RHFiniteAffineIntervals.v5.challenge_interval_079722_full,
    `RHFiniteAffineIntervals.v5.challenge_interval_0798_full,
    `RHFiniteAffineIntervals.v5.challenge_interval_0801_full,
    `RHFiniteAffineIntervals.v5.challenge_strict_count_08,
    `RHFiniteAffineIntervals.v5.challenge_strict_count_08_sharp,
    `RHFrontier.LocalizedNetwork.source_norm,
    `RHFrontier.LocalizedNetwork.actual_source_signed,
    `RHFrontier.LocalizedNetwork.actual_source_finite_family,
    `RHFrontier.LocalizedNetwork.actual_source_sharp_count]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing typed theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Nonstandard axiom in {root}: {axioms}"
    logInfo m!"LOCALIZED_STD3 {root}"
  for (root, argument) in #[
      (`FapSignedLogMoment.v3.challenge_signed_log_cap,"hNorm"),
      (`RHFiniteAffineIntervals.v5.challenge_interval_08_full,"hSigned"),
      (`RHFiniteAffineIntervals.v5.challenge_interval_079722_full,"hSigned"),
      (`RHFiniteAffineIntervals.v5.challenge_interval_0798_full,"hSigned"),
      (`RHFiniteAffineIntervals.v5.challenge_interval_0801_full,"hSigned"),
      (`RHFiniteAffineIntervals.v5.challenge_strict_count_08,"hSigned"),
      (`RHFiniteAffineIntervals.v5.challenge_strict_count_08_sharp,"hSigned")] do
    let some (.thmInfo info) := env.find? root | throwError "Missing input proof {root}"
    unless (usedArguments info.value).any (fun row => row.1==argument && row.2) do
      throwError "Unused graph edge {root} / {argument}"
    logInfo m!"LOCALIZED_ARGUMENT {root} / {argument}"
  for root in #[`RHFrontier.LocalizedNetwork.actual_source_signed,
      `RHFrontier.LocalizedNetwork.actual_source_finite_family,
      `RHFrontier.LocalizedNetwork.actual_source_sharp_count] do
    let closure := typeAndValueClosure env [root]
    for needed in #[`RHFrontier.D13NormProvider.signed_of_norm,
        `RHFrontier.LocalizedNetwork.source_norm,
        `RH080Next.FFTPV.FapMain.source_first_actual_norm,
        `RH080Next.FFTPV.FapMain.actual_main_result,
        `RHFrontier.D13SourceSamples.sample_error_real,
        `RHFrontier.D13SourceSamples.source_sample_error,
        `RHFrontier.D13SourceSamples.actual_samples,
        `RHFrontier.FapSourceBuffer.actual_source_projection,
        `RHFrontier.FapSourceBuffer.actual_live_buffer,
        `RHFrontier.FapMomentPV.source_output_qspec,
        `RHFrontier.FapMomentPV.actual_source_main_result,
        `RH080Next.FapPV.actual_source_scalar_output] do
      unless closure.contains needed do throwError "Missing actual source edge {root}->{needed}"
      logInfo m!"LOCALIZED_SOURCE_EDGE {root}->{needed}"
    for forbidden in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,
        `Buthe.v1.theorem_2_theta,`RH080.Estimates.ButheTheta1617,
        `FixedFap.sample_error_real,
        `RHFrontier.NormCoupling.fap_source_dilated_signed_log_cap] do
      if closure.contains forbidden then throwError "Excluded dependency reached {root}->{forbidden}"
  let sharp := typeAndValueClosure env [`RHFrontier.LocalizedNetwork.actual_source_sharp_count]
  for needed in #[`RHFrontier.D13Amplitude.amplitude_0692,
      `RHFrontier.D13Amplitude.strict_count_0692,
      `RHFrontier.D13Transfer.central_08_lower] do
    unless sharp.contains needed do throwError "Missing sharper count edge {needed}"
    logInfo m!"LOCALIZED_COUNT_EDGE {needed}"
  if sharp.contains `CMSExplicitInputs.v1.historical_finite_gap then
    throwError "Sharp count acquired an unnecessary historical source premise"
  logInfo "LOCALIZED_CANONICAL_AUDIT_PASS roots=12 used_graph_arguments=7 source_edges=36 count_edges=3"

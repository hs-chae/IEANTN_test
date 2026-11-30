/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheLogSourceAPI
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command

private def logValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

private partial def logClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then logClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => logClosure env rest seen
      | some info =>
        let values := ((logValue? info).map Expr.getUsedConstants).getD {}
        logClosure env (info.type.getUsedConstants.toList ++ values.toList ++ rest) seen

run_cmd do
  let env ← getEnv
  for root in #[`ButheRepair.LogPV.SourceAPI.source_main,
      `ButheRepair.LogPV.SourceAPI.source_log_word,
      `ButheRepair.LogPV.SourceAPI.source_log_word_of_eq,
      `ButheRepair.LogPV.Execution.atanh_call,
      `ButheRepair.LogPV.Execution.log_call,
      `ButheRepair.LogPV.Execution.endpoint_call] do
    let some (.thmInfo _) := env.find? root | throwError "Missing source-log root {root}"
    let axs ← collectAxioms root
    unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Nonstandard source-log axiom {root}: {axs}"
    let all := logClosure env [root]
    for forbidden in #[`Lean.ofReduceBool, `Lean.trustCompiler, `sorryAx,
        `Buthe.v1.theorem_2_theta, `Buthe.v1.theorem_2_theta_lower] do
      if all.contains forbidden then throwError "Forbidden source-log dependency {root}:{forbidden}"
    logInfo m!"BUTHE_LOG_STD3 {root}"
  let all := logClosure env [`ButheRepair.LogPV.SourceAPI.source_log_word_of_eq]
  for required in #[`ButheRepair.LogPV.actual_source_syntax,
      `ButheRepair.LogPV.SourceAPI.source_main,
      `ButheRepair.LogPV.Execution.endpoint_call,
      `ButheRepair.LogPV.Execution.example_call,
      `ButheRepair.LogPV.Execution.log_call,
      `ButheRepair.LogPV.Execution.atanh_call,
      `ButheRepair.LogPV.Execution.derivation_adequate,
      `ButheRepair.LogPV.Execution.stmt,
      `ButheRepair.LogPV.Execution.call,
      `ButheRepair.LogPV.Math.logLower_spec_1e7,
      `ButheRepair.LogPV.anchor_atanh_lower_ast,
      `ButheRepair.LogPV.anchor_log_lower_ast,
      `ButheRepair.LogPV.endpoint_log_lower_ast,
      `RH080Next.ScalarHost.mainOutput] do
    unless all.contains required do throwError "Missing source-log proof edge {required}"
    logInfo m!"BUTHE_LOG_REQUIRED_EDGE {required}"
  for forbidden in #[`RHFrontier.FinitePsiPV.LogBounds.logLower_spec,
      `RHFrontier.FinitePsiPV.LogBounds.binaryScale_spec_16383] do
    if all.contains forbidden then throwError "Old narrow log theorem entered endpoint closure {forbidden}"
  logInfo "BUTHE_LOG_SOURCE_API_AUDIT_PASS_6_ROOTS_14_EDGES_NO_NATIVE_NO_SORRY"

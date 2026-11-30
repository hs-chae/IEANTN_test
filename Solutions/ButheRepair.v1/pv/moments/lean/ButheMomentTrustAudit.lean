/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheMomentSourceAPI
import Lean
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean Elab Command
namespace ButheRepair.MomentPV.Audit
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
  let root := `ButheRepair.MomentPV.Execution.source_moments
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
    throwError m!"Unexpected source-moment axiom: {axioms}"
  let closure := valueClosure env [root]
  let required := #[`ButheRepair.MomentPV.actual_source_syntax,
    `GoldbachDirect.Correspondence.supportedProgramSyntax_sound,
    `GoldbachDirect.Correspondence.preprocessingAccepted_sound,
    `ButheRepair.MomentPV.Execution.moment_call,
    `ButheRepair.MomentPV.Execution.moment_loop_run,
    `ButheRepair.MomentPV.Execution.is_prime_call,
    `ButheRepair.BooleanPrimeMath.isPrimeValue_correct,
    `ButheRepair.BooleanPrimeMath.primeLoop_correct,
    `ButheRepair.MomentPV.Execution.derivation_adequate,
    `ButheRepair.MomentPV.Execution.fuel_step,
    `ButheRepair.MomentPV.Execution.moment_execution_correct,
    `ButheRepair.PackedMoments.packedSummary_count_moment]
  for name in required do
    unless closure.contains name do
      throwError m!"Required actual source/execution/correctness join missing: {name}"
  for bad in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,`Buthe.v1.theorem_2_theta] do
    if closure.contains bad then throwError m!"Forbidden moment dependency: {bad}"
  logInfo m!"BUTHE_MOMENT_SOURCE_AXIOMS {axioms}"
  logInfo "BUTHE_MOMENT_SOURCE_TRUST_AUDIT_PASS independent-syntax actual-C-AST original-fuel-adequacy prime-correctness moment-loop checked-uint64 numerical-join no-native no-sorry"
end ButheRepair.MomentPV.Audit

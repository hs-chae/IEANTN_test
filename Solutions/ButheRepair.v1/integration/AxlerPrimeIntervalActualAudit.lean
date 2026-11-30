/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import AxlerPrimeIntervalActual
import Lean
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean Elab Command
namespace ButheRepair.AxlerPrimeInterval.ActualAudit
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
  let root := `ButheRepair.AxlerPrimeInterval.actual_prime_in_interval
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
    throwError m!"Unexpected actual interval axiom: {axioms}"
  let closure := valueClosure env [root]
  for required in #[`ButheRepair.Global.theta_le_self,
      `ButheRepair.Axler.axler_piecewise,
      `ButheRepair.ThetaPV.Signed.SourceAPI.actual_output,
      `ButheRepair.MomentPV.Execution.source_moments,
      `ButheRepair.LogPV.SourceAPI.source_log_word,
      `ButheRepair.MomentPV.Execution.derivation_adequate,
      `GoldbachDirect.Correspondence.supportedProgramSyntax_sound] do
    unless closure.contains required do
      throwError m!"Actual source-first interval dependency missing: {required}"
  for bad in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,`Buthe.v1.theorem_2_theta] do
    if closure.contains bad then throwError m!"Forbidden actual interval dependency: {bad}"
  logInfo m!"BUTHE_AXLER_ACTUAL_INTERVAL_AXIOMS {axioms}"
  logInfo "BUTHE_AXLER_ACTUAL_INTERVAL_AUDIT_PASS source-first-thetaUpper moment-source log-source original-adequacy threshold22560200000 cutoff10^19 only-named-finitePsi-globalPsi-Table1 no-false-theta no-native no-sorry"
end ButheRepair.AxlerPrimeInterval.ActualAudit

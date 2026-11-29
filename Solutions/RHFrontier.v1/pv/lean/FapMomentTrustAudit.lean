/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapMomentSourceFinal
import FapMomentControl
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
    `RHFrontier.FapMomentPV.actual_source_syntax,
    `RHFrontier.FapMomentPV.checkedSyntax_sound,
    `RHFrontier.FapMomentPV.actual_upper_two,
    `RHFrontier.FapMomentPV.actual_lower_four,
    `RHFrontier.FapMomentPV.actual_abs_six,
    `RHFrontier.FapMomentPV.actual_main_output,
    `RHFrontier.FapMomentPV.actual_source_main_result,
    `RHFrontier.FapMomentPV.source_output_qspec,
    `RHFrontier.FapMomentPV.source_first_rational_caps,
    `RHFrontier.FapMomentControl.kernel_only_rational_caps]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Forbidden transitive axiom {root}: {axioms}"
    logInfo m!"MOMENT_AXIOMS {root}: {axioms}"
  let edges := #[
    (`RHFrontier.FapMomentPV.actual_source_main_result,
      `RHFrontier.FapMomentPV.actual_source_syntax),
    (`RHFrontier.FapMomentPV.actual_source_main_result,
      `RHFrontier.FapMomentPV.actual_main_output),
    (`RHFrontier.FapMomentPV.source_first_rational_caps,
      `RHFrontier.FapMomentPV.source_output_qspec),
    (`RHFrontier.FapMomentPV.source_first_rational_caps,
      `RHFrontier.FapMomentPV.actual_source_main_result),
    (`RHFrontier.FapMomentPV.actual_main_output,`RHFrontier.FapMomentPV.actual_upper_two),
    (`RHFrontier.FapMomentPV.actual_main_output,`RHFrontier.FapMomentPV.actual_lower_four),
    (`RHFrontier.FapMomentPV.actual_main_output,`RHFrontier.FapMomentPV.actual_abs_six)]
  for (parent,child) in edges do
    let some info := env.find? parent | throwError "Missing proof parent {parent}"
    let some value := proofValue? info | throwError "Missing proof body {parent}"
    unless value.getUsedConstants.contains child do
      throwError "Missing actual proof edge {parent}->{child}"
    logInfo m!"MOMENT_EDGE {parent}->{child}"
  let required := #[`RHFrontier.FapMomentPV.actual_source_syntax,
    `RHFrontier.FapMomentPV.actual_upper_two,`RHFrontier.FapMomentPV.actual_lower_four,
    `RHFrontier.FapMomentPV.actual_abs_six,
    `RHFrontier.MomentCertificates.signed_second_source_bound,
    `RHFrontier.MomentCertificates.signed_fourth_source_bound,
    `RHFrontier.MomentCertificates.absolute_sixth_source_bound]
  let sourceClosure := valueClosure env [`RHFrontier.FapMomentPV.source_first_rational_caps]
  let controlClosure := valueClosure env [`RHFrontier.FapMomentControl.kernel_only_rational_caps]
  for item in required do
    unless sourceClosure.contains item do throwError "Required source/value dependency absent {item}"
  for item in #[`RHFrontier.FapMomentPV.actual_source_syntax,
      `RHFrontier.FapMomentPV.actual_upper_two,`RHFrontier.FapMomentPV.actual_lower_four,
      `RHFrontier.FapMomentPV.actual_abs_six,`RHFrontier.FapMomentPV.program,
      `RHFrontier.FapMomentPV.Execution.call] do
    if controlClosure.contains item then throwError "C provider contaminates moment-only control {item}"
  let some info := env.find? `RHFrontier.FapMomentPV.source_output_qspec |
    throwError "Missing output transport"
  let some value := proofValue? info | throwError "Missing output transport proof"
  unless (leadingUses value).any (fun item => item.1=="h" && item.2) do
    throwError "Actual source-output premise not consumed"
  logInfo "MOMENT_TRUST_AUDIT_PASS roots=10 edges=7 source-3executions-consumed control-moment-layer-only no-native no-sorry"

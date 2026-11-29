/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiSourceFinal
import FinitePsiKernelControl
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
  let roots := #[`RHFrontier.FinitePsiEndpointPV.actual_source_syntax,
    `RHFrontier.FinitePsiEndpointPV.actual_endpoint_check,
    `RHFrontier.FinitePsiEndpointPV.fixed_source_model_refinement,
    `RHFrontier.FinitePsiEndpointPV.actual_source_main_result,
    `RHFrontier.FinitePsiEndpointPV.source_output_check,
    `RHFrontier.FinitePsiEndpointPV.source_output_budgets,
    `RHFrontier.FinitePsiEndpointPV.source_output_psi_08033,
    `RHFrontier.FinitePsiEndpointPV.source_first_psi_08033,
    `RHFrontier.FinitePsiPV.KernelControl.kernel_only_psi_08033]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing theorem {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Unexpected axiom {root}: {axioms}"
    logInfo m!"PSI_AXIOMS {root}: {axioms}"
  let edges := #[
    (`RHFrontier.FinitePsiEndpointPV.fixed_source_model_refinement,
      `RHFrontier.FinitePsiEndpointPV.actual_endpoint_check),
    (`RHFrontier.FinitePsiEndpointPV.actual_main_model_output,
      `RHFrontier.FinitePsiEndpointPV.fixed_source_model_refinement),
    (`RHFrontier.FinitePsiEndpointPV.actual_source_main_result,
      `RHFrontier.FinitePsiEndpointPV.actual_source_syntax),
    (`RHFrontier.FinitePsiEndpointPV.source_output_check,
      `RHFrontier.FinitePsiEndpointPV.actual_main_model_output),
    (`RHFrontier.FinitePsiEndpointPV.source_output_budgets,
      `RHFrontier.FinitePsiEndpointPV.source_output_check),
    (`RHFrontier.FinitePsiEndpointPV.source_output_psi_08033,
      `RHFrontier.FinitePsiEndpointPV.source_output_budgets),
    (`RHFrontier.FinitePsiEndpointPV.source_first_psi_08033,
      `RHFrontier.FinitePsiEndpointPV.actual_source_main_result)]
  for (parent,child) in edges do
    let some info := env.find? parent | throwError "Missing parent {parent}"
    let some body := proofValue? info | throwError "Missing proof body {parent}"
    unless body.getUsedConstants.contains child do throwError "Missing edge {parent}->{child}"
    logInfo m!"PSI_EDGE {parent}->{child}"
  let closure := valueClosure env [`RHFrontier.FinitePsiEndpointPV.source_first_psi_08033]
  let control := valueClosure env [`RHFrontier.FinitePsiPV.KernelControl.kernel_only_psi_08033]
  let required := #[`RHFrontier.FinitePsiEndpointPV.actual_source_syntax,
    `RHFrontier.FinitePsiEndpointPV.actual_endpoint_check,
    `RHFrontier.FinitePsiPV.CheckModel.all_endpoint_cells_checked,
    `RHFrontier.FinitePsiPV.LogBounds.logLower_spec,
    `RHFrontier.PNT.primePowerBase_correct,
    `RHFrontier.PNT.prefix_real_enclosure,
    `RHFrontier.PNT.psi_08033_from_milli_endpoints]
  for root in required do
    unless closure.contains root do throwError "Required source/math proof missing: {root}"
  for root in #[`RHFrontier.FinitePsiEndpointPV.program,
      `RHFrontier.FinitePsiEndpointPV.actual_source_syntax,
      `RHFrontier.FinitePsiEndpointPV.actual_endpoint_check,
      `RHFrontier.FinitePsiEndpointPV.Execution.call] do
    if control.contains root then throwError "Source provider leaked into kernel-only control {root}"
  for name in [`RHFrontier.FinitePsiEndpointPV.source_output_check,
      `RHFrontier.FinitePsiEndpointPV.source_output_psi_08033] do
    let some info := env.find? name | throwError "Missing source output theorem {name}"
    let some body := proofValue? info | throwError "Missing source output proof"
    unless (leadingUses body).any (fun item => item.1=="actual" && item.2) do
      throwError "Actual source output premise not consumed {name}"
  logInfo "PSI_TRUST_AUDIT_PASS roots=9 edges=7 actual-C-MAIN-source-status-checks-logs-primepowers-allreal-consumed control-source-free no-native no-sorry"

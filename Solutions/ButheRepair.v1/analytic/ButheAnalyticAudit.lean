/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheHighRange
import ButheAxlerBridge
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 2000000
open Lean Elab Command

private def butheDeclarationValue? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | _ => none

private partial def butheClosure (env : Environment) (queue : List Name)
    (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | n :: rest =>
    if seen.contains n then butheClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => butheClosure env rest seen
      | some info =>
        let values := (butheDeclarationValue? info).map Expr.getUsedConstants |>.getD {}
        butheClosure env (info.type.getUsedConstants.toList ++ values.toList ++ rest) seen

private partial def butheUsedArguments : Expr → List (String × Bool)
  | .lam n _ body _ => (n.toString, body.hasLooseBVar 0) :: butheUsedArguments body
  | .mdata _ body => butheUsedArguments body
  | _ => []

run_cmd do
  let env ← getEnv
  let roots := #[`ButheRepair.Analytic.signed_transfer,
    `ButheRepair.Analytic.finite_analytic_caps,
    `ButheRepair.Analytic.prime_theta_left_eq_sub,
    `ButheRepair.Analytic.theta_eq_left_cell,
    `ButheRepair.Analytic.prime_left_of_right,
    `ButheRepair.Analytic.highrange_caps,
    `ButheRepair.Analytic.corrected_upper,
    `ButheRepair.Analytic.corrected_195,
    `ButheRepair.Analytic.highrange_prime_left,
    `ButheRepair.Analytic.full_prime_left,
    `ButheRepair.Lee.finite_bridge,
    `ButheRepair.Axler.axler_piecewise]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Missing analytic root {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Nonstandard analytic axiom {root}: {axioms}"
    let all := butheClosure env [root]
    for forbidden in #[`Buthe.v1.theorem_2_theta, `Buthe.v1.theorem_2_theta_lower,
        `SignedTheta.ButheTheta, `Lean.ofReduceBool, `Lean.trustCompiler, `sorryAx] do
      if all.contains forbidden then throwError "Forbidden analytic dependency {root}:{forbidden}"
    logInfo m!"BUTHE_ANALYTIC_STD3 {root}"
  for (root, needed) in [
      (`ButheRepair.Analytic.highrange_caps, #[`ButheRepair.Analytic.finite_analytic_caps,
        `SignedTheta.cap_global, `Buthe.v1.theorem_2_psi,
        `Buthe.v1.table_1_interval_bounds, `ButheNumerics.v1.eq_6_2]),
      (`ButheRepair.Analytic.full_prime_left, #[`ButheRepair.Analytic.highrange_prime_left,
        `ButheRepair.Analytic.prime_left_of_right, `IEANTN.primeThetaLeft]),
      (`ButheRepair.Lee.finite_bridge, #[`ButheRepair.Lee.FiniteLeeInput,
        `ButheRepair.Analytic.GlobalPsiBand, `ButheRepair.Lee.theta_abs_12000]),
      (`ButheRepair.Axler.axler_piecewise, #[`ButheRepair.Axler.axler_row20,
        `ButheRepair.Axler.axler_restricted, `SignedTheta.theta_table_caps,
        `Buthe.v1.theorem_2_psi, `Buthe.v1.table_1_interval_bounds])] do
    let all := butheClosure env [root]
    for child in needed do
      unless all.contains child do throwError "Missing analytic edge {root}:{child}"
      logInfo m!"BUTHE_ANALYTIC_EDGE {root} -> {child}"
  let lee := butheClosure env [`ButheRepair.Lee.finite_bridge]
  for forbidden in #[`Buthe.v1.table_1_interval_bounds, `ButheNumerics.v1.eq_6_2,
      `ButheRepair.Analytic.FinitePsiBand, `SignedTheta.cap_global] do
    if lee.contains forbidden then throwError "Extraneous numerical input in Lee bridge:{forbidden}"
  for (root, params) in [
      (`ButheRepair.Analytic.highrange_caps, ["finite", "global", "table"]),
      (`ButheRepair.Analytic.corrected_195, ["finiteTheta", "finitePsi", "globalPsi", "table"]),
      (`ButheRepair.Analytic.full_prime_left, ["finiteLeft", "finitePsi", "globalPsi", "table"]),
      (`ButheRepair.Lee.finite_bridge, ["finite", "global"]),
      (`ButheRepair.Axler.axler_piecewise, ["global", "table"])] do
    let some (.thmInfo info) := env.find? root | throwError "Missing theorem {root}"
    for param in params do
      unless (butheUsedArguments info.value).any (fun r => r.1 == param && r.2) do
        throwError "Unused analytic proof input {root}:{param}"
  logInfo "BUTHE_ANALYTIC_AUDIT_PASS roots12 source_edges16 no_false_theta no_native finite_hypotheses_used"

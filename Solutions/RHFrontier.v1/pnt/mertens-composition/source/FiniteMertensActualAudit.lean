/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FiniteMertensActual
import Lean

open Lean Meta Elab Command
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

private def finiteMertensValue : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none

/-- Both the type and proof value are inspected at every visited declaration. -/
private partial def finiteMertensClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then finiteMertensClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | none => finiteMertensClosure env rest visited
      | some info =>
        let children := info.type.getUsedConstants.toList ++
          ((finiteMertensValue info).map (fun v => v.getUsedConstants.toList)).getD []
        finiteMertensClosure env (children ++ rest) visited

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let roots := #[`RHFrontier.FiniteMertensActual.from_published_psi_table,
      `RHFrontier.FiniteMertensActual.actual_reciprocal_sum]
    for root in roots do
      let axioms ← collectAxioms root
      unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
        throwError "Unapproved finite Mertens axiom {root}: {axioms}"
      logInfo m!"FINITE_MERTENS_ACTUAL_ROOT {root}: {axioms}"
      let used := finiteMertensClosure env [root]
      for forbidden in #[`Buthe.v1.theorem_2_theta, `Buthe.v1.theorem_2_theta_lower,
          `SignedTheta.ButheTheta, `RHFrontier.PNT.IntegerThetaUpper,
          `RHFrontier.PNT.RealThetaUpperSlack, `RHFrontier.PNT.integer_theta_upper_slack,
          `LeeNosalRHTheta.v1.theta_error, `Lean.ofReduceBool, `sorryAx] do
        if used.contains forbidden then
          throwError "Forbidden false/integer/LN/native/admit edge {root}->{forbidden}"
      let .thmInfo info ← getConstInfo root | throwError "Expected theorem {root}"
      lambdaTelescope info.value fun args body => do
        if args.size < 5 then throwError "Missing five source proof arguments {root}"
        for i in [:5] do
          unless body.containsFVar (args[i]!).fvarId! do
            throwError "Unused mathematical/source input {root} at {i}"
        logInfo m!"FINITE_MERTENS_FIVE_ARGUMENTS_USED {root}"
    let .thmInfo composition ← getConstInfo roots[0]! |
      throwError "Missing actual composition"
    for needed in #[`RHReciprocalMertens.v1.challenge_finite_bound,
        `FiniteThetaSafe.v1.challenge_bounds] do
      unless composition.value.getUsedConstants.contains needed do
        throwError "Missing direct canonical proof-value application {needed}"
      logInfo m!"FINITE_MERTENS_DIRECT_CANONICAL_VALUE_EDGE {roots[0]!}->{needed}"
    for root in roots do
      let used := finiteMertensClosure env [root]
      for needed in #[`RHReciprocalMertens.v1.challenge_finite_bound,
          `FiniteThetaSafe.v1.challenge_bounds,
          `RHFrontier.A04.PopulationRepair.actual_safe_caps,
          `SignedTheta.cap_global,
          `RHFrontier.ReciprocalMertens.SafeFinite.actual_from_safe] do
        unless used.contains needed do
          throwError "Missing actual provider-to-observable support {root}->{needed}"
        logInfo m!"FINITE_MERTENS_ACTUAL_PROVIDER_EDGE {root}->{needed}"
    logInfo "FINITE_MERTENS_ACTUAL_AUDIT_PASS roots2 directcanonical2 closure10 sourceargs10 forbidden18"

#print axioms RHFrontier.FiniteMertensActual.from_published_psi_table
#print axioms RHFrontier.FiniteMertensActual.actual_reciprocal_sum

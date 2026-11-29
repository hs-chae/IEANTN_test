/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import BRNormClosedConsumers
import Lean
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
open Lean Elab Command

private def body? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none

private partial def typeAndValueClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then typeAndValueClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | none => typeAndValueClosure env rest visited
      | some info =>
        let children := info.type.getUsedConstants.toList ++
          ((body? info).map (fun value => value.getUsedConstants.toList)).getD []
        typeAndValueClosure env (children ++ rest) visited

private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

run_cmd do
  let env ← getEnv
  let roots := #[`BRFourierInput.v1.challenge_norm_identity,
    `RHFrontier.Network.source_dilated_slabs_six_inputs,
    `RHFrontier.Network.source_population_curve_six_inputs,
    `RHFrontier.Network.source_population_count_six_inputs,
    `RHFrontier.Network.source_density_one_six_inputs]
  for root in roots do
    unless env.contains root do throwError "Missing closed norm consumer {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Forbidden transitive axiom {root}: {axioms}"
    logInfo m!"BR_CLOSED_AXIOMS {root}: {axioms}"
  for root in roots[1:] do
    let closure := typeAndValueClosure env [root]
    unless closure.contains `RHFrontier.BRNorm.prove_BR_norm do
      throwError "General Poisson proof not consumed: {root}"
    let some info := env.find? root | throwError "Missing consumer {root}"
    let some value := body? info | throwError "Missing proof {root}"
    if (leadingUses value).any (fun pair => pair.1 == "hNormIdentity") then
      throwError "Norm literature assumption retained: {root}"
    logInfo m!"BR_CLOSED_POISSON_EDGE {root}"
  let edges := #[
    (`RHFrontier.Network.source_dilated_slabs_six_inputs,
      `RH080Next.FFTPV.FapMain.source_first_actual_norm),
    (`RHFrontier.Network.source_dilated_slabs_six_inputs,
      `RHFrontier.FapMomentPV.actual_source_main_result),
    (`RHFrontier.Network.source_population_count_six_inputs,
      `RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm)]
  for (root,needed) in edges do
    unless (typeAndValueClosure env [root]).contains needed do
      throwError "Actual numerical-source provider absent: {root}->{needed}"
    logInfo m!"BR_CLOSED_SOURCE_EDGE {root}->{needed}"
  let closure := typeAndValueClosure env roots.toList
  for forbidden in #[`FKS2Numerics.v1.nu_asymp_e30_le,
      `Buthe.v2.lemma_3_bounds,`ButheNumerics.v1.lemma_3_constant_gt_at_10,
      `Buthe.v1.theorem_2_theta] do
    if closure.contains forbidden then throwError "Quarantined source used: {forbidden}"
  logInfo "BR_CLOSED_NETWORK_AUDIT_PASS roots=5 poisson_edges=4 actual_C_edges=3 quarantines_excluded=4"

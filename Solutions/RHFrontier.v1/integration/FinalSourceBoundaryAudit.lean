/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalDilatedFrontier
import PopulationCanonicalConsumers
import FinitePsiSourceFinal
import PNTNetworkSolutions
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
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`RHFrontier.Network.source_first_dilated_slabs,
    `RHFrontier.FinitePsiEndpointPV.source_first_psi_08033,
    `RHWeightedPopulation.v3.source_closed_population_count,
    `RHWeightedPopulation.v3.source_closed_density_one,
    `RHFrontier.NetworkPNT.pi_signed_Li,
    `RHFrontier.NetworkPNT.pi_interval_strict_gain,
    `RHFrontier.NetworkPNT.bw_weighted_zero,
    `RHFrontier.NetworkPNT.gm_psi_upper]
  for root in roots do
    unless env.contains root do throwError "Missing final root {root}"
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Forbidden final axiom {root}: {axioms}"
    logInfo m!"FINAL_BOUNDARY_AXIOMS {root}: {axioms}"
  let closure := typeAndValueClosure env roots.toList
  for forbidden in #[`FKS2Numerics.v1.nu_asymp_e30_le,
      `Buthe.v2.lemma_3_bounds, `ButheNumerics.v1.lemma_3_constant_gt_at_10,
      `Buthe.v1.theorem_2_theta] do
    if closure.contains forbidden then
      throwError "Quarantined inherited source predicate occurs in final closure: {forbidden}"
    logInfo m!"FINAL_BOUNDARY_EXCLUDES {forbidden}"
  let checks := #[(`FapSignedLogMoment.v2.challenge_signed_log_cap, "hNorm"),
    (`RHFiniteAffineIntervals.v4.challenge_interval_08_full, "hNorm"),
    (`RHFiniteAffineIntervals.v4.challenge_interval_08_full, "hSigned"),
    (`RHWeightedPopulation.v3.challenge_population_curve, "hNorm")]
  for (root, argument) in checks do
    let some info := env.find? root | throwError "Missing consumer {root}"
    let some value := body? info | throwError "Missing proof body {root}"
    unless (leadingUses value).any (fun x => x.1 == argument && x.2) do
      throwError "Supporting argument not consumed {root}.{argument}"
    logInfo m!"FINAL_BOUNDARY_CONSUMES {root}.{argument}"
  logInfo "FINAL_SOURCE_BOUNDARY_AUDIT_PASS roots=8 exclusions=4 consumers=4 type-and-value-closure no-native no-sorry"

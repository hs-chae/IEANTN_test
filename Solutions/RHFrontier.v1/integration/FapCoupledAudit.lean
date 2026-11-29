/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapCoupledConsumers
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
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm,
    `RHFrontier.FapCoupled.fap_coupled_08_full_of_norm,
    `RHFrontier.FapCoupled.fap_coupled_074_full_of_norm,
    `RHFrontier.FapCoupled.fap_coupled_075_full_of_norm,
    `RHFrontier.FapCoupled.source_fap_coupled_08_full,
    `RHFrontier.FapCoupled.source_fap_coupled_074_full,
    `RHFrontier.FapCoupled.source_fap_coupled_075_full] do
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Nonstandard coupled axiom {root}: {axioms}"
    logInfo m!"COUPLED_AXIOMS {root}: {axioms}"
  for (parent,child) in #[(`RHFrontier.FapCoupled.source_fap_coupled_08_full, `RH080Next.FFTPV.FapMain.source_first_actual_norm),
    (`RHFrontier.FapCoupled.source_fap_coupled_08_full, `RHFrontier.NormCoupling.fap_source_norm_coupled_cap),
    (`RHFrontier.FapCoupled.source_fap_coupled_074_full, `RH080Next.FFTPV.FapMain.source_first_actual_norm),
    (`RHFrontier.FapCoupled.source_fap_coupled_074_full, `RHFrontier.NormCoupling.fap_source_norm_coupled_cap),
    (`RHFrontier.FapCoupled.source_fap_coupled_075_full, `RH080Next.FFTPV.FapMain.source_first_actual_norm),
    (`RHFrontier.FapCoupled.source_fap_coupled_075_full, `RHFrontier.NormCoupling.fap_source_norm_coupled_cap),
    (`RHFrontier.NormCoupling.fap_source_norm_coupled_cap, `RHFrontier.FapMomentPV.source_first_rational_caps),
    (`RHFrontier.NormCoupling.fap_source_norm_coupled_cap, `RHFrontier.NormCoupling.signed_log_affine_coupled_le),
    (`RHFrontier.NormCoupling.fap_source_norm_coupled_cap, `RHFrontier.CoupledScalars.coupled_taylor_upper),
    (`RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm, `RHFrontier.Analytic.actual_prime_interval_of_residual_signed),
    (`RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm, `RHFrontier.CoupledScalars.residual_08_181),
    (`RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm, `RHFrontier.CoupledScalars.residual_074_67),
    (`RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm, `RHFrontier.CoupledScalars.residual_075_76)] do
    let some info := env.find? parent | throwError "Missing parent {parent}"
    let some value := proofValue? info | throwError "Missing proof {parent}"
    unless value.getUsedConstants.contains child do throwError "Missing coupled edge {parent}->{child}"
    logInfo m!"COUPLED_EDGE {parent}->{child}"
  let closure := valueClosure env [`RHFrontier.FapCoupled.source_fap_coupled_08_full]
  for required in #[`RH080Next.FFTPV.FapMain.source_first_actual_norm,
      `RHFrontier.FapMomentPV.source_first_rational_caps,
      `RHFrontier.NormCoupling.signed_log_coupled_of_lower,
      `RHFrontier.CoupledScalars.coupled_taylor_upper] do
    unless closure.contains required do throwError "Missing coupled numerical/math path {required}"
  let some info := env.find? `RHFrontier.FapCoupled.fap_coupled_strict_interval_of_norm |
    throwError "Missing generic actual-prime consumer"
  let some value := proofValue? info | throwError "Missing actual-prime proof"
  for argument in #["hNorm", "hSigned"] do
    unless (leadingUses value).any (fun x => x.1 == argument && x.2) do
      throwError "Actual source allowance not consumed {argument}"
  logInfo "COUPLED_SOURCE_TRUST_AUDIT_PASS roots=7 edges=13 actual-C-norm-and-C-moments-to-full-real-prime-consumers no-native no-sorry"

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeMeshCanonical
import Lean
open Lean Elab Command
private def controlBody? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none
private partial def controlClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then controlClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | none => controlClosure env rest visited
      | some info =>
        let children := info.type.getUsedConstants.toList ++
          ((controlBody? info).map (fun value => value.getUsedConstants.toList)).getD []
        controlClosure env (children ++ rest) visited
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let roots := #[`RHRealCubePrimes.v1.fourth_successor_of_count,
    `RHRealCubePrimes.v1.challenge_four_prime_iff,
    `RHRealCubePrimes.v1.challenge_mesh_density,
    `RHRealCubePrimes.v1.challenge_fourth_successor,
    `RHRealCubePrimes.v1.actual_octic, `RHRealCubePrimes.v1.closed_four_prime_iff,
    `RHRealCubePrimes.v1.closed_mesh_density, `RHRealCubePrimes.v1.closed_fourth_successor]
  for root in roots do
    let ax ← Lean.collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved axiom {root}: {ax}"
    logInfo m!"CUBE_MESH_ROOT {root}: {ax}"
  let rank := controlClosure env [`RHRealCubePrimes.v1.closed_fourth_successor]
  for n in #[`RHRealCubePrimes.v1.challenge_fourth_successor,
      `RHRealCubePrimes.v1.fourth_successor_of_count,
      `RHRealCubePrimes.v1.closed_four_prime_iff,
      `RHRealCubePrimes.v1.challenge_four_prime_iff, `RHRealCubePrimes.v1.actual_octic,
      `CubeWindow.four_iff, `CubeWindow.Cert.finite_four,
      `PrimeInterval.v4.challenge_optimized_strict_family,
      `PrimeKernelInputs.v3.challenge_octic_family_explicit_formula,
      `PrimeKernelInputs.v4.challenge_optimized_family_zero_estimate] do
    unless rank.contains n do throwError m!"Missing actual cube/rank edge {n}"
    logInfo m!"CUBE_MESH_RANK_EDGE {n}"
  let mesh := controlClosure env [`RHRealCubePrimes.v1.closed_mesh_density]
  for n in #[`RHRealCubePrimes.v1.challenge_mesh_density,
      `RHRealCubePrimes.v1.actual_octic, `CubeWindow.cubic_mesh_density] do
    unless mesh.contains n do throwError m!"Missing actual mesh edge {n}"
    logInfo m!"CUBE_MESH_DENSITY_EDGE {n}"
  for n in rank ++ mesh do
    if n.toString.startsWith "Buthe" || n.toString.startsWith "RHFrontier.IntegerTheta" ||
        n.toString == "RH080Next.FiniteGap.HistoricalFiniteGap" ||
        n.toString == "CMSExplicitInputs.v1.historical_finite_gap" ||
        n.toString.startsWith "CubeOccupancy" then
      throwError m!"Excluded theta/integer/history path {n}"
  logInfo "CUBE_MESH_AUDIT_PASS roots8 edges13 no_theta_no_history"

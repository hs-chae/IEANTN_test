/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeOccupancyCanonical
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
  for root in #[`RHCubeOccupancy.v1.actual_history,
      `RHCubeOccupancy.v1.challenge_four_prime_profile] do
    let ax ← Lean.collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved axiom {root}: {ax}"
    logInfo m!"CUBE_OCCUPANCY_ROOT {root}: {ax}"
  let closure := controlClosure env [`RHCubeOccupancy.v1.challenge_four_prime_profile]
  for n in #[`RHCubeOccupancy.v1.actual_history,`CubeOccupancy.uniform_iff,
      `CubeOccupancy.all_cubes,`CubeOccupancy.counter_9,
      `RHFrontier.BRNorm.prove_BR_norm,
      `RH080Next.Explicit.cms_zero_partial_summation_kernel] do
    unless closure.contains n do throwError m!"Missing actual occupancy edge {n}"
    logInfo m!"CUBE_OCCUPANCY_EDGE {n}"
  for n in closure do
    if n.toString.startsWith "Buthe" || n.toString.startsWith "RHFrontier.IntegerTheta" then
      throwError m!"Excluded false or unproved integer-theta path {n}"
  logInfo "CUBE_OCCUPANCY_AUDIT_PASS roots2 edges6 history_explicit"

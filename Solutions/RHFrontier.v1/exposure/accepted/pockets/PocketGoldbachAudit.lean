/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PocketGoldbachCanonical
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
  let roots := #[`RHPrimeCubePockets.v1.challenge_pocket_count,
    `RHLocalGoldbach.v1.challenge_represented_profile,
    `RHLocalGoldbach.v1.closed_represented_profile]
  for root in roots do
    let ax ← Lean.collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved axiom {root}: {ax}"
    logInfo m!"POCKET_GOLDBACH_ROOT {root}: {ax}"
  let closed := controlClosure env [`RHLocalGoldbach.v1.closed_represented_profile]
  for required in #[`RHPrimeCubePockets.v1.challenge_pocket_count,
      `RHLocalGoldbach.v1.challenge_represented_profile,
      `RHFrontier.C27Independent.actual_prime_end_collars,
      `CubeCollars.fap_amplitude_sharp,
      `RHFrontier.BRNorm.prove_BR_norm,
      `RH080Next.Explicit.cms_zero_partial_summation_kernel,
      `RHFrontier.CubeGoldbach.prime_pocket_sumset,
      `IEANTN.CubePrimePockets.sumset_size,`IEANTN.CubePrimePockets.total_reps,`IEANTN.CubePrimePockets.even_span] do
    unless closed.contains required do throwError m!"Missing graph edge {required}"
    logInfo m!"POCKET_GOLDBACH_EDGE {required}"
  for n in closed do
    if n.toString.startsWith "ButheTheta" || n.toString.startsWith "ButheIntegerInput" ||
        n.toString.startsWith "RHFrontier.IntegerTheta" ||
        n.toString == "RH080Next.FiniteGap.HistoricalFiniteGap" ||
        n.toString.startsWith "CubeOccupancy" then
      throwError m!"Excluded source/premise path {n}"
  logInfo "POCKET_GOLDBACH_AUDIT_PASS roots3 required_edges10"

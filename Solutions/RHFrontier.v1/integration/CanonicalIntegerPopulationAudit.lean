/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CanonicalIntegerPopulation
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
  let roots := #[`PrimePopulationFrontier.v2.challenge_full_family_exp10,
    `PrimePopulationFrontier.v2.challenge_small_family1423,
    `PrimePopulationFrontier.v2.challenge_density_one1423,
    `PrimePopulationFrontier.v2.challenge_shifted_sqrt1423,
    `RHPrimeIndexFrontier.v2.challenge_shifted_block1423,
    `RHPrimeIndexFrontier.v2.challenge_growing_rank1423]
  for root in roots do
    unless env.contains root do throwError "Missing repaired root {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError "Forbidden transitive axiom {root}: {axioms}"
    logInfo m!"INTEGER_REPAIR_AXIOMS {root}: {axioms}"
  let closure := typeAndValueClosure env roots.toList
  if closure.contains `Buthe.v1.theorem_2_theta then
    throwError "False printed all-real theta premise retained"
  unless closure.contains `ButheIntegerInput.v1.theta_upper_integer do
    throwError "Missing explicit integer literature premise"
  unless closure.contains `RHFrontier.PNT.integer_theta_upper_slack do
    throwError "Corrected one-unit floor interpolation not consumed"
  let checks := #[(`PrimePopulationFrontier.v2.challenge_full_family_exp10,"hTheta"),
    (`PrimePopulationFrontier.v2.challenge_small_family1423,"hTheta"),
    (`PrimePopulationFrontier.v2.challenge_small_family1423,"hFamily"),
    (`PrimePopulationFrontier.v2.challenge_density_one1423,"hFamily"),
    (`PrimePopulationFrontier.v2.challenge_shifted_sqrt1423,"hFamily"),
    (`RHPrimeIndexFrontier.v2.challenge_shifted_block1423,"hWindow"),
    (`RHPrimeIndexFrontier.v2.challenge_growing_rank1423,"hBlock")]
  for (root,arg) in checks do
    let some info := env.find? root | throwError "Missing consumer {root}"
    let some value := body? info | throwError "Missing proof value {root}"
    unless (leadingUses value).any (fun pair => pair.1 == arg && pair.2) do
      throwError "Unconsumed declared graph edge {root}.{arg}"
    logInfo m!"INTEGER_REPAIR_CONSUMES {root}.{arg}"
  logInfo "INTEGER_CANONICAL_REPAIR_PASS roots=6 edges=7 excludes-false-real includes-integer-unit-slack"

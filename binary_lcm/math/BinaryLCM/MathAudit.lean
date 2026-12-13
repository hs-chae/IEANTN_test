/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BinaryLCM.SourceAlgorithm
import Lean.Util.CollectAxioms

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let roots : Array (Name × Nat) := #[
    (`BinaryLCM.reference_checked, 0), (`BinaryLCM.reference_extent, 0),
    (`BinaryLCM.reference_trace, 0), (`BinaryLCM.greedy_output, 0),
    (`BinaryLCM.source_output, 0), (`BinaryLCM.returned_checked, 2),
    (`BinaryLCM.covered_of_returned, 7), (`BinaryLCM.gap_of_finite, 2),
    (`BinaryLCM.quantitative_of_finite, 4)]
  for (name, numParams) in roots do
    let decl ← getConstInfo name
    unless decl matches .thmInfo _ do throwError "Missing theorem body for {name}"
    -- Count the binders syntactically: a definitional alias for a quantified
    -- conclusion (e.g. StrictGap) is itself the return value.
    let rec count : Expr → Nat
      | .forallE _ _ body _ => count body + 1
      | _ => 0
    unless count decl.type == numParams do
      throwError "Unexpected type for {name} ({count decl.type} binders): {decl.type}"
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do throwError "{name} depends on {axioms}"
    logInfo m!"{name} : {decl.type}\naxioms = {axioms}"

#check @BinaryLCM.primeTest_sound
#check @BinaryLCM.finite_of_checked
#check @E1Tertiary.LcmSurplus.quantitative_of_gap
#check @E1Tertiary.LcmTail.gap
#print Dusart2018.v1.proposition_5_4

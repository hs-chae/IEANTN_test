/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BinaryLCM.Final
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Meta Elab Command

private partial def proofClosure (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n then seen else
    let seen := seen.insert n
    match env.find? n with
    | none => seen
    | some ci =>
      ci.getUsedConstantsAsSet.foldl (fun acc child =>
        if [`BinaryLCM, `LCMSourcePV, `E1Tertiary, `Arm64].any (fun scope => scope.isPrefixOf (privateToUserName child)) then
          proofClosure env child acc
        else acc) seen

-- An exact type annotation verifies every binder of the closed integration.
example : ∀ (_ : Dusart2018.v1.proposition_5_4) (n : ℕ), 10712529 ≤ n →
    ∃ m : ℕ, m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := BinaryLCM.quantitative

example : (∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125) := BinaryLCM.finite_from_binary

run_cmd liftTermElabM do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`BinaryLCM.fixed_output_eq, `BinaryLCM.realized_cover,
    `BinaryLCM.finite_from_binary, `BinaryLCM.quantitative, `BinaryLCM.quantitative_positive]
  for name in roots do
    let decl ← getConstInfo name
    unless decl matches .thmInfo _ do throwError "Missing theorem body: {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "{name} depends on {axioms}"
    logInfo m!"{name} : {decl.type}\naxioms = {axioms}"
  let closure := proofClosure env `BinaryLCM.quantitative {}
  let required := #[`BinaryLCM.finite_from_binary, `BinaryLCM.realized_cover,
    `BinaryLCM.fixed_output_eq, `BinaryLCM.entry_trace, `BinaryLCM.Hints.afterFirst,
    `BinaryLCM.trace_sound, `BinaryLCM.model_step, `BinaryLCM.initialCpu_valid,
    `BinaryLCM.producer_correct, `BinaryLCM.stores_eq_reference, `BinaryLCM.output_readback,
    `BinaryLCM.initial_fetch, `BinaryLCM.Image.bytes,
    `Arm64.CpuProgram.fetchMem, `Arm64.decode, `Arm64.execInstPure,
    `BinaryLCM.returned_checked,
    `BinaryLCM.covered_of_returned, `BinaryLCM.greedy_output, `BinaryLCM.reference_checked,
    `BinaryLCM.gap_of_finite, `E1Tertiary.LcmSurplus.quantitative_of_gap, `E1Tertiary.LcmTail.gap]
  for name in required do
    unless closure.contains name do throwError "Absent from actual quantitative proof: {name}"
    logInfo m!"quantitative reaches {name}"
  -- The first output has its own arbitrary-entry proof in entry_trace. The next
  -- 453 outputs use the independently checked chunks of the fixed machine replay.
  for i in [1:454] do
    let chunk := Name.str `BinaryLCM.Hints s!"trace{i}"
    unless closure.contains chunk do throwError "Missing returned-word trace: {chunk}"
  logInfo "453 suffix store proofs and the symbolic first-store proof are reachable."
  for name in #[`E1Tertiary.LcmFinal.quantitative, `E1Tertiary.PrimeCover.covered3273] do
    if closure.contains name then throwError "Independent historical finite provider: {name}"
  logInfo "Historical finite-provider bypass check passed."

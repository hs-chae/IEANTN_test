import ASL.Consumer
import ASL.DecodeSharedBindings
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Meta Elab Command

private partial def walk (env : Environment) (name : Name) (seen : NameSet) : NameSet :=
  if seen.contains name then seen else
    let seen := seen.insert name
    match env.find? name with
    | none => seen
    | some ci => ci.getUsedConstantsAsSet.foldl (fun acc child =>
      if [`BinaryLCM,`Arm64,`LCMSourcePV,`E1Tertiary].any
          (fun ns => ns.isPrefixOf (privateToUserName child)) then walk env child acc else acc) seen

open BinaryLCM
example : ∀ s : Reference.State, Reference.ValidEntry s →
    ∃ t, Reference.Post Reference.tick s t ∧ Reference.readback t = reference := Reference.producer_correct

example : ∀ (_ : Dusart2018.v1.proposition_5_4) (n : ℕ), 10712529 ≤ n →
    ∃ m : ℕ, m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := Reference.quantitative

run_cmd liftTermElabM do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext,`Quot.sound,`Classical.choice]
  let roots := #[`BinaryLCM.ASL.xml_decode_parameters,`BinaryLCM.Reference.initialEntry,
    `BinaryLCM.Reference.empty_library_faults,
    `BinaryLCM.Reference.step_agrees,`BinaryLCM.Reference.producer_correct,
    `BinaryLCM.Reference.fixed_output_eq,`BinaryLCM.Reference.actual_termination,
    `BinaryLCM.Reference.realized_cover,`BinaryLCM.Reference.execution_and_quantitative,
    `BinaryLCM.Reference.quantitative,`BinaryLCM.Reference.quantitative_positive]
  for name in roots do
    let ci ← getConstInfo name
    unless ci matches .thmInfo _ do throwError "missing proof for {name}"
    let ax ← collectAxioms name
    unless ax.all allowed.contains do throwError "{name} has unexpected kernel axioms {ax}"
    logInfo m!"{name} : {ci.type}\naxioms = {ax}"
  let closure := walk env `BinaryLCM.Reference.quantitative {}
  for k in #[`BinaryLCM.Reference.execution_and_quantitative,`BinaryLCM.Reference.realized_cover,
      `BinaryLCM.Reference.fixed_output_eq,`BinaryLCM.Reference.producer_correct,
      `BinaryLCM.Reference.step_agrees,`BinaryLCM.Reference.tick,`BinaryLCM.Reference.executeWord,
      `BinaryLCM.ASL.SharedBindings.resolves_official,`BinaryLCM.ASL.XML.decode,`BinaryLCM.ASL.SourceLocals.Terminates,`BinaryLCM.ASL.CoreLanguage.specialise_sound,
      `BinaryLCM.ASL.Multiply.exec_iff,`BinaryLCM.ASL.Carry.official_dm64,
      `BinaryLCM.ASL.Control.condition_agreement,`BinaryLCM.ASL.Platform.branchTo,
      `BinaryLCM.ASL.Platform.fetch,`BinaryLCM.ASL.Platform.runSTR,`BinaryLCM.ASL.Platform.runRET,
      `BinaryLCM.Reference.codeImage_write_slot,`BinaryLCM.entry_trace,`BinaryLCM.readback_eq,
      `BinaryLCM.returned_checked,`BinaryLCM.covered_of_returned,`BinaryLCM.gap_of_finite,
      `E1Tertiary.LcmSurplus.quantitative_of_gap,`E1Tertiary.LcmTail.gap] do
    unless closure.contains k do throwError "missing source or application dependency {k}"
    logInfo m!"quantitative reaches {k}"
  for k in #[`BinaryLCM.quantitative,`BinaryLCM.finite_from_binary,`BinaryLCM.realized_cover,
      `E1Tertiary.LcmFinal.quantitative,`E1Tertiary.PrimeCover.covered3273] do
    if closure.contains k then throwError "bypassed the returned reference buffer via {k}"
  logInfo "Reference-to-historical proof dependency checks passed."

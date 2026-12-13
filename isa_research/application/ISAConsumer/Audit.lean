import ISAConsumer.Closed
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
namespace ISAConsumer.Audit
open Lean Meta Elab Command

/-- Walk elaborated values across all namespaces, including third-party
definitions. Declaration types and import edges are never enqueued. -/
private partial def visit (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then visit env rest seen else
    let seen := seen.insert name
    match (env.find? name).bind (fun info => info.value? true) with
    | none => visit env rest seen
    | some term => visit env (term.getUsedConstants.toList ++ rest) seen

def requirePaths (root : Name) (required rejected : List Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  for name in root :: required do
    unless env.contains name do throwError "unloaded declaration in value audit: {name}"
  let seen := visit env [root] {}
  logInfo m!"VALUE CLOSURE {root} covers {seen.toList.length} constants across all namespaces"
  for k in required do
    unless seen.contains k do throwError "missing proof-value path from {root} to {k}"
    logInfo m!"VALUE {root} reaches {k}"
  for k in rejected do
    if seen.contains k then throwError "unexpected proof-value path from {root} to {k}"
    logInfo m!"VALUE {root} excludes {k}"


run_cmd liftTermElabM do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in [`ISAConsumer.quantitative_positive, `ISAConsumer.execution_and_quantitative,
      `ISAConsumer.returned_cover, `ISAConsumer.expected_checked, `FreshA64.Application.machine_returns,
      `FreshA64.Application.every_successful_return, `FreshA64.Application.canonicalEntry_ok,
      `FreshA64.Application.codeLoaded_of_bytes, `FreshA64.Application.exampleMap_ok] do
    let info ← getConstInfo name
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do throwError "unexpected axioms {name}: {axioms}"
    logInfo m!"AXIOMS {name}: {axioms}\n{info.type}"
  let forbidden := [`BinaryLCM.producer_correct, `BinaryLCM.realized_cover,
    `BinaryLCM.finite_from_binary, `BinaryLCM.quantitative, `BinaryLCM.quantitative_positive,
    `BinaryLCM.reference_checked, `BinaryLCM.Reference.producer_correct,
    `BinaryLCM.LanguageReference.execution_and_quantitative, `LCMSourcePV.PrimeCover.Math.run,
    `Arm64.execInstPure, `Arm64.decode, `sorryAx]
  requirePaths `ISAConsumer.quantitative_positive [`ISAConsumer.execution_and_quantitative,
    `ISAConsumer.returned_cover, `ISAConsumer.expected_checked, `FreshA64.Application.canonicalEntry_ok,
    `FreshA64.Application.machine_returns, `FreshA64.Application.fill_read,
    `FreshA64.Application.checked_rows, `FreshA64.Application.rows_sound, `FreshA64.Application.readback,
    `FreshA64.fetch, `FreshA64.decode, `FreshA64.eval, `FreshA64.stepIn,
    `FreshA64.Application.Path.terminatesIn, `BinaryLCM.covered_of_returned,
    `BinaryLCM.quantitative_of_finite, `BinaryLCM.gap_of_finite,
    `E1Tertiary.LcmSurplus.quantitative_of_gap] forbidden
end ISAConsumer.Audit

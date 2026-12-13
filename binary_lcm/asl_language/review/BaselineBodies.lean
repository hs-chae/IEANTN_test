import ASL.Audit
import BinaryLCM.Final
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Baseline-only independent review. Edges below come exclusively from constant
values. An elaborated body can still contain implicit types, proof arguments and
choice witnesses. Therefore a printed path is interpreted with the source code.
Unrelated library namespaces are leaves in this inventory. -/
namespace BinaryLCM.LanguageBaselineReview
open Lean Elab Command

private def relevant (n : Name) : Bool :=
  [`BinaryLCM, `LCMSourcePV, `Arm64, `E1Tertiary].any
    (·.isPrefixOf (privateToUserName n))

private abbrev Paths := Std.HashMap Name (List Name)

private partial def levels (env : Environment) (frontier : Array Name)
    (seen : Paths) : Paths := Id.run do
  if frontier.isEmpty then return seen
  let mut next := #[]
  let mut found := seen
  for parent in frontier do
    if let some info := env.find? parent then
      if let some body := info.value? true then
        for child in body.getUsedConstants do
          if relevant child && !found.contains child then
            found := found.insert child (child :: seen.getD parent [parent])
            next := next.push child
  return levels env next found

private def roots : List Name :=
  [`BinaryLCM.ASL.xml_decode_parameters, `BinaryLCM.Reference.initialEntry,
   `BinaryLCM.Reference.step_agrees, `BinaryLCM.Reference.producer_correct,
   `BinaryLCM.Reference.actual_termination, `BinaryLCM.Reference.fixed_output_eq,
   `BinaryLCM.Reference.realized_cover, `BinaryLCM.Reference.execution_and_quantitative,
   `BinaryLCM.Reference.quantitative_positive, `BinaryLCM.producer_correct,
   `BinaryLCM.fixed_output_eq, `BinaryLCM.finite_from_binary, `BinaryLCM.quantitative,
   `BinaryLCM.quantitative_positive]

run_cmd do
  let env := (← getEnv).setExporting false
  for root in roots do
    let some info := env.find? root | throwError "missing {root}"
    let ax ← Lean.collectAxioms root
    unless ax.all (fun n => [`propext, `Quot.sound, `Classical.choice].contains n) do
      throwError "unrecognized axioms {ax}"
    logInfo m!"BASE TYPE {root} : {info.type}\nBASE AXIOMS {root} {ax}"
  for root in [`BinaryLCM.Reference.tick, `BinaryLCM.Reference.quantitative_positive] do
    let paths := levels env #[root] (({} : Paths).insert root [root])
    for target in [`BinaryLCM.Reference.realized_cover, `BinaryLCM.Reference.step_agrees,
        `BinaryLCM.Reference.transfer, `BinaryLCM.ASL.xml_decode_parameters,
        `BinaryLCM.Reference.executeWord, `BinaryLCM.ASL.CoreLanguage.condCall,
        `BinaryLCM.ASL.CoreLanguage.sumCall, `BinaryLCM.ASL.CoreLanguage.specialise_sound,
        `BinaryLCM.ASL.Control.condition_agreement, `Arm64.ConditionHolds,
        `Arm64.execInstPure, `Arm64.decode, `BinaryLCM.entry_trace,
        `BinaryLCM.finite_from_binary, `BinaryLCM.reference,
        `BinaryLCM.covered_of_returned, `E1Tertiary.LcmSurplus.quantitative_of_gap] do
      if let some path := paths.get? target then
        logInfo m!"VALUE PATH {root} -> {target} = {String.intercalate " -> " (path.reverse.map fun n => (privateToUserName n).toString)}"
      else
        logInfo m!"NO VALUE PATH (scoped) {root} -> {target}"
    if root == `BinaryLCM.Reference.tick then
      for target in [`Arm64.execInstPure, `BinaryLCM.entry_trace, `BinaryLCM.reference] do
        if paths.contains target then throwError "unexpected old execution/oracle edge: {target}"
    else
      for target in [`BinaryLCM.Reference.realized_cover, `BinaryLCM.Reference.step_agrees,
          `BinaryLCM.covered_of_returned, `E1Tertiary.LcmSurplus.quantitative_of_gap] do
        unless paths.contains target do throwError "missing {target}"
      if paths.contains `BinaryLCM.finite_from_binary then throwError "old finite shortcut"

end BinaryLCM.LanguageBaselineReview

#print BinaryLCM.Reference.ValidEntry
#print BinaryLCM.Reference.Post
#print BinaryLCM.Reference.FirstReturn
#print BinaryLCM.Reference.runCall
#print BinaryLCM.Reference.executeWord
#print BinaryLCM.Reference.dispatch
#print BinaryLCM.Reference.linkedTick
#print BinaryLCM.Reference.tick
#print BinaryLCM.Reference.LiveAgreement
#print BinaryLCM.ASL.CoreLanguage.condCall
#print BinaryLCM.ASL.Control.SourceRuns
#print BinaryLCM.ASL.CoreLanguage.sumCall
#print BinaryLCM.ASL.Carry.Official

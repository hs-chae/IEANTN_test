import ASLLang.Consumer
import ASL.Consumer
import BinaryLCM.Final
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

namespace BinaryLCM.LanguageReference.Audit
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
  for name in root :: (required ++ rejected) do
    unless env.contains name do throwError "unloaded declaration in value audit: {name}"
  let seen := visit env [root] {}
  logInfo m!"VALUE CLOSURE {root} covers {seen.toList.length} constants across all namespaces"
  for k in required do
    unless seen.contains k do throwError "missing proof-value path from {root} to {k}"
    logInfo m!"VALUE {root} reaches {k}"
  for k in rejected do
    if seen.contains k then throwError "unexpected proof-value path from {root} to {k}"
    logInfo m!"VALUE {root} excludes {k}"

/-- Accepting any old theorem with the same type would make deletion of the
independent comparison invisible. This gate is also exercised on a baseline
root of definitionally identical type by the external negative controls. -/
def checkProvider (root : Name) : MetaM Unit :=
  requirePaths root [
    `BinaryLCM.LanguageReference.execution_and_quantitative,`BinaryLCM.LanguageReference.realized_cover,
    `BinaryLCM.LanguageReference.producer_correct,`BinaryLCM.LanguageReference.step_agrees,
    `BinaryLCM.LanguageReference.tick_eq,`BinaryLCM.LanguageReference.ACL.legacy_compatibility,
    `BinaryLCM.LanguageReference.Lisp.selected,`BinaryLCM.LanguageReference.Arithmetic.interpreter_refines_reference,
    `BinaryLCM.LanguageReference.Arithmetic.multiply_equal,`BinaryLCM.LanguageReference.Orr.scoped_0,
    `BinaryLCM.LanguageReference.Fields.writeNZCV_eq,`BinaryLCM.LanguageReference.Fields.typedEqual_eq,
    `BinaryLCM.LanguageReference.staticUInt_equal,`BinaryLCM.entry_trace,
    `BinaryLCM.Reference.readback_project,`BinaryLCM.covered_of_returned,`BinaryLCM.gap_of_finite,`E1Tertiary.LcmSurplus.quantitative_of_gap] [
    `BinaryLCM.Reference.producer_correct,`BinaryLCM.Reference.fixed_output_eq,`BinaryLCM.Reference.realized_cover,
    `BinaryLCM.Reference.quantitative_positive,`BinaryLCM.quantitative,`BinaryLCM.finite_from_binary,
    `BinaryLCM.realized_cover,`BinaryLCM.quantitative_positive]

run_cmd liftTermElabM do
  let prefixName := `BinaryLCM.LanguageReference
  let names := [`ACL.lookup_rules,`ACL.legacy_compatibility,`Fields.typedEqual_eq,`Fields.writeNZCV_eq,
    `Orr.no_hoist,`Arithmetic.interpreter_refines_reference,`Arithmetic.multiply_equal,
    `decode_agrees,`step_agrees,`initialEntry,`producer_correct,`actual_termination,`all_paths_return,`fixed_output_eq,
    `realized_cover,`finite_from_binary,`execution_and_quantitative,`quantitative_positive]
  for short in names do
    let name := prefixName ++ short
    let ci ← getConstInfo name
    unless ci matches .thmInfo _ do throwError "missing theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "{name} has unexpected axioms {ax}"
    logInfo m!"{name} : {ci.type}\nAXIOMS {ax}"
  checkProvider (prefixName ++ `quantitative_positive)
  requirePaths (prefixName ++ `tick) ([`ACL.loadedRules,`ACL.eval,`Orr.execute,`Fields.writeNZCV,
    `Fields.typedEqual,`Arithmetic.addWithCarry,`Arithmetic.multiplyService,`staticUInt,`condition].map
      (prefixName ++ ·) ++ [`BinaryLCM.ASL.XML.decode,`BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.fetch»,`BinaryLCM.ASL.SharedBindings.Resolves]) [
    `Arm64.execInstPure,`Arm64.ConditionHolds,`BinaryLCM.entry_trace,`BinaryLCM.reference,
    `BinaryLCM.ASL.CoreLanguage.condCall,`BinaryLCM.ASL.CoreLanguage.sumCall]

end BinaryLCM.LanguageReference.Audit

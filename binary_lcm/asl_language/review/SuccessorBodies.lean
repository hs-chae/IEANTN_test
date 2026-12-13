import ASLLang.Consumer
import ASL.Consumer
import BinaryLCM.Final
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! The independent reviewer checks the runtime and proof graphs separately.
Edges come from values only. Elaboration can embed proof terms or types inside
a value. The printed witnesses are read alongside their definitions. -/
namespace BinaryLCM.LanguageSuccessorReview
open Lean Elab Command

private abbrev Paths := Std.HashMap Name (List Name)

private def relevant (n : Name) : Bool :=
  [`BinaryLCM, `LCMSourcePV, `Arm64, `E1Tertiary].any
    (·.isPrefixOf (privateToUserName n))

private partial def walk (env : Environment) (parents : Array Name) (seen : Paths) : Paths := Id.run do
  if parents.isEmpty then return seen
  let mut next := #[]
  let mut paths := seen
  for parent in parents do
    if let some info := env.find? parent then
      if let some body := info.value? true then
        for child in body.getUsedConstants do
          if relevant child && !paths.contains child then
            paths := paths.insert child (child :: seen.getD parent [parent])
            next := next.push child
  return walk env next paths

private def showPaths (root : Name) (required forbidden : List Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let some rootInfo := env.find? root | throwError "missing graph root: {root}"
  unless (rootInfo.value? true).isSome do throwError "graph root has no value: {root}"
  for target in required ++ forbidden do
    unless env.contains target do throwError "unknown queried declaration: {target}"
  logInfo m!"RESOLVED {root} and {required.length} required, {forbidden.length} forbidden declarations"
  let graph := walk env #[root] (({} : Paths).insert root [root])
  for target in required do
    let some path := graph.get? target | throwError "required value path absent: {root} -> {target}"
    logInfo m!"VALUE {String.intercalate " -> " (path.reverse.map fun n => (privateToUserName n).toString)}"
  for target in forbidden do
    if graph.contains target then throwError "forbidden value path: {root} -> {target}"
    logInfo m!"NO SCOPED VALUE PATH {root} -> {target}"

private def roots : List Name := [`decode_agrees,`initialEntry,`step_agrees,`producer_correct,
  `actual_termination,`all_paths_return,`fixed_output_eq,`realized_cover,`finite_from_binary,
  `execution_and_quantitative,`quantitative,`quantitative_positive]

private def ref (n : Name) : Name := `BinaryLCM.LanguageReference ++ n

run_cmd do
  let env := (← getEnv).setExporting false
  for n in roots do
    let root := ref n
    let some info := env.find? root | throwError "missing {root}"
    let axs ← Lean.collectAxioms root
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unrecognized axiom in {root}: {axs}"
    logInfo m!"TYPE {root} : {info.type}\nAXIOMS {root} {axs}"
  showPaths (ref `tick)
    (([`Arithmetic.addWithCarry,`Arithmetic.readRules,
       `ACL.run,`ACL.eval,`ACL.compile,`Lisp.release,`ControlInput.stmtDefinition,
       `Arithmetic.Input.binop,`Arithmetic.Input.primitive,`FieldInput.widthSource,
       `Fields.writeNZCV,`Fields.typedEqual,`Arithmetic.multiplyService,`Arithmetic.referenceQuotient,`Orr.execute,`Orr.inferHoist,`staticUInt,`condition].map ref) ++
      [`BinaryLCM.ASL.Inputs.addWithCarry,`BinaryLCM.ASL.XML.decode])
    [`Arm64.execInstPure,`Arm64.decode,`Arm64.ConditionHolds,`BinaryLCM.entry_trace,
      `BinaryLCM.reference,`BinaryLCM.ASL.CoreLanguage.sumCall,`BinaryLCM.ASL.CoreLanguage.condCall]
  showPaths (ref `all_paths_return) ([`actual_termination,`path_hits_return,`producer_correct].map ref) []
  showPaths (ref `quantitative_positive)
    (([`execution_and_quantitative,`realized_cover,`fixed_output_eq,`producer_correct,
       `step_agrees,`tick_eq,`control_equal,`ACL.legacy_compatibility,`condition_equal,
       `Arithmetic.interpreter_refines_reference,`Arithmetic.cast_compatibility,
       `Arithmetic.power_compatibility,`Arithmetic.executable_power_agrees,`Orr.adapt_equal,`Lisp.selected,
       `Fields.typedEqual_eq,`Fields.writeNZCV_eq,`Arithmetic.multiply_equal,`staticUInt_equal].map ref) ++
      [`BinaryLCM.Reference.transfer,`BinaryLCM.covered_of_returned,
       `E1Tertiary.LcmSurplus.quantitative_of_gap])
    [`BinaryLCM.Reference.quantitative_positive,`BinaryLCM.Reference.realized_cover,
     `BinaryLCM.finite_from_binary,`BinaryLCM.quantitative_positive]

end BinaryLCM.LanguageSuccessorReview

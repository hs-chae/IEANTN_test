import AslClosure.Machine
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command
namespace AslClosure.Audit

private def owned (n : Name) :=
  [`AslClosure,`BinaryLCM].any (·.isPrefixOf (privateToUserName n))

private partial def visit (env : Environment) (front : List Name) (paths : NameMap (List Name)) :
    NameMap (List Name) := Id.run do
  let parent :: todo := front | return paths
  let mut seen := paths
  let mut next := []
  if let some info := env.find? parent then
    if let some value := info.value? true then
      for c in value.getUsedConstants do
        if owned c && !(seen.contains c) then
          seen := seen.insert c (c :: (paths.find? parent).get!)
          next := c :: next
  return visit env (todo ++ next) seen

private def checkPaths (fromName : Name) (toNames : List Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let paths := visit env [fromName] (({} : NameMap (List Name)).insert fromName [fromName])
  for t in toNames do
    let some path := paths.find? t | throwError "no proof or runtime value edge {fromName} -> {t}"
    logInfo m!"VALUE {String.intercalate " -> " (path.reverse.map Name.toString)}"

run_cmd do
  checkPaths ``tick [``add64,``or64,``and64,``xor64,``not64,``Source.primitive,``Source.dispatch,
    ``Legacy.call,``Legacy.run,``Legacy.invoke,``Legacy.usesBody,``Legacy.primitiveNames,``Legacy.Condition.sourced,``Legacy.Endian.execute,``Legacy.Endian.sourced,``Legacy.Endian.lower,``Legacy.Endian.elSource,
    ``Legacy.Endian.source,``Legacy.Condition.pred,``Legacy.Condition.officialText,
    ``Legacy.ConditionInput.scopeDecl,``Legacy.ConditionInput.implicit,``Legacy.ConditionInput.getField,`AslClosure.Legacy.select._f,``Legacy.parse,``Legacy.readEnum,
    ``Legacy.Input.callBody,``Legacy.Input.caseStmt,``BinaryLCM.ASL.XML.sharedBody,``DDI.Input.andBits,``DDI.Input.orBits,``DDI.Input.notBits,``DDI.Input.addBits,``Source.functionCall,``BinaryLCM.LanguageReference.ACL.loadedRules,``BinaryLCM.ASL.XML.decode]
  checkPaths ``tick_eq [``Legacy.library_bound,``Legacy.condition_rules_checked,``Legacy.Endian.profile_result,``Legacy.Endian.selection,``Legacy.Endian.levels_loaded,
    ``Legacy.Endian.sourced_equal,``Legacy.Condition.sourced_equal,``Legacy.Condition.execution_agrees,``Legacy.Condition.ordered_writes,``Legacy.Condition.program_eq,``Legacy.read_checked,``Legacy.table_call,``Legacy.body_dispatch,``Legacy.ordered_returns,``Legacy.shift_all,``Legacy.extend_all,
    ``binary_implements,``unary_implements,``typed_binary,``DDI.rule_binding,``DDI.legacy_satisfies,``DDI.unique,``legacy_read,``acl_read]
  checkPaths ``store_aligned [``Legacy.Endian.selection,``Legacy.Endian.sourced_equal,
    ``BinaryLCM.ASL.Platform.memWrite_eq]
  for root in [``store_aligned,``Legacy.Endian.el0_only,``Legacy.Endian.higher_only,``Legacy.Endian.a32_only,
    ``Legacy.Condition.ordered_writes,``Legacy.Condition.conjunction_skips_right,
    ``Legacy.Condition.execution_agrees,``Legacy.bool_hoists,``Legacy.ordered_returns,``Legacy.sourceCalls_equal,``Legacy.library_bound,
    ``Legacy.assign_outer,``expression_equal,``orr_interface_equal,``DDI.mixed_add,``tick_eq,``typed_binary,``unequal_width,``binary_implements,``unary_implements] do
    let axs ← Lean.collectAxioms root
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "{root} has unexpected axioms: {axs}"
    logInfo m!"AXIOMS {root}: {axs}"

end AslClosure.Audit

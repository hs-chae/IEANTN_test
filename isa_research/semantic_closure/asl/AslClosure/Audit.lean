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
    ``DDI.Input.andBits,``DDI.Input.orBits,``DDI.Input.notBits,``DDI.Input.addBits,``Source.functionCall,``BinaryLCM.LanguageReference.ACL.loadedRules,``BinaryLCM.ASL.XML.decode]
  checkPaths ``tick_eq [``binary_implements,``unary_implements,``typed_binary,``DDI.rule_binding,``DDI.legacy_satisfies,``DDI.unique,``legacy_read,``acl_read]
  for root in [``expression_equal,``orr_interface_equal,``DDI.mixed_add,``tick_eq,``typed_binary,``unequal_width,``binary_implements,``unary_implements] do
    let axs ← Lean.collectAxioms root
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "{root} has unexpected axioms: {axs}"
    logInfo m!"AXIOMS {root}: {axs}"

end AslClosure.Audit

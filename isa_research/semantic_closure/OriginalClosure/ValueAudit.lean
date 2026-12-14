import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace OriginalClosure.ValueAudit
open Lean Meta
private partial def values (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | n :: rest =>
    if seen.contains n then values env rest seen else
    let more := ((env.find? n).bind (·.value? true)).map (·.getUsedConstants.toList)
    values env (more.getD [] ++ rest) (seen.insert n)

def requirePaths (root : Name) (required forbidden : List Name) : MetaM Unit := do
  let found := values (← getEnv) [root] {}
  for n in required do
    unless found.contains n do throwError "missing proof value path {root} to {n}"
    logInfo m!"VALUE PATH {root} to {n}"
  for n in forbidden do
    discard <| getConstInfo n
    if found.contains n then throwError "old closed endpoint in proof of {root}: {n}"

end OriginalClosure.ValueAudit

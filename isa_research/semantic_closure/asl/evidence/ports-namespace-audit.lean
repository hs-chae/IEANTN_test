import AslClosure.Audit
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (n, i) in env.constants.toList do
    if (`AslClosure).isPrefixOf (privateToUserName n) then
      count := count + 1
      if i matches .axiomInfo _ then throwError "axiom in closure namespace {n}"
  logInfo m!"{count} ASL closure declarations checked"

import AslClosure.Condition

namespace AslClosure.Legacy.Condition
open BinaryLCM.ASL

/-- The validated Decode locals supply the actual conditions at all 41 code offsets. -/
theorem branch_sites :
    (List.range 41).filterMap (fun k => do
      let .bits 4 cc ← (Local.frozenEnv k).lookup "condition" | none
      pure (k,cc)) = [(3,2),(9,3),(13,1),(17,2),(19,3),(27,9),(31,3),(36,2),(39,3)] := by
  decide +kernel

/-- Quantify over the independently supplied flag bits at the four condition encodings
which occur in the binary, including the short-circuited two-field LS condition. -/
theorem reached_branch_flags : ∀ n z c v : Bool,
    execute Control.procedure ⟨2,n,z,c,v⟩ = some c ∧
    execute Control.procedure ⟨3,n,z,c,v⟩ = some (!c) ∧
    execute Control.procedure ⟨1,n,z,c,v⟩ = some (!z) ∧
    execute Control.procedure ⟨9,n,z,c,v⟩ = some ((!c) || z) := by decide +kernel

/-- Deleting the implicit declaration makes the first selected branch assignment fault.
Case-arm block scopes cannot invent the outer result binding. -/
theorem missing_declaration_faults (s : Env) (r : Expr) (v : Value)
    (reads : Expr.eval standard (child s) r = some v)
    (missing : (child s).assign "result" v = none) :
    select standard s (.bits 3 1)
      (.arm 3 1 none (.set "result" r) .none) = .fault s := by
  simp [select,standard,run,reads,missing,exitScope,child] at *

end AslClosure.Legacy.Condition

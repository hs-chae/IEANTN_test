import ASLLang.Fields
import ASLLang.Orr

namespace BinaryLCM.LanguageReference.MutationWitnesses
open ACL

/-- Swap only the then/else operands in the independently extracted ACL2 clause. -/
def swapped : Clauses := { condClause := ControlInput.condWords.map fun token =>
  if token == "s.then" then "s.else" else if token == "s.else" then "s.then" else token }

theorem swapped_parses : compile swapped = some ⟨true,false,false,true⟩ := by decide +kernel
theorem deleted_sequence : compile { seqClause := [] } = none := by decide +kernel

private def branchInterface : Interface Bool Unit where
  guardValue b _ := some (b,b)
  leaf s _ := .returning s ()
  push := id
  pop := id

private def branch : Stmt := .cond (.boolean []) (.leaf []) .error

theorem changed_branch :
    (loadedRules.map (fun r => eval r branchInterface branch true)) = some (.returning true ()) ∧
    ((compile swapped).map (fun r => eval r branchInterface branch true)) = some .error := by
  rw [lookup_rules,swapped_parses]
  exact ⟨rfl,rfl⟩

/-- NZCV = 1000. Historical grouped assignment writes the head to the low end. -/
theorem changed_flags :
    Fields.writeNZCV 8 = some ⟨true,false,false,false⟩ ∧
    Fields.writeNZCV 8 ≠ some ⟨false,false,false,true⟩ := by
  rw [Fields.writeNZCV_eq]
  exact ⟨rfl,by decide⟩

end BinaryLCM.LanguageReference.MutationWitnesses

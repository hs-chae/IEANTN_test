import ASL.DecodeBytes
import ASL.DecodeTexts
import ASL.DecodeLocals
import ASL.DecodeDocuments
import ASL.OperationSource

namespace BinaryLCM.ASL.DocumentInput

/-- All input values and statement text for the first source-level Decode state
    come directly from the selected page of the Arm XML. -/
def state (d : Decoded) : Option Local.Config := do
  let doc ← Documents.document d.file
  let p ← XML.page doc d.file d.encoding
  let env ← p.fields.mapM fun f => do
    return (f.name,Local.Value.bits f.width (← d.get? f.name))
  let raw ← XML.passages doc d.encoding ["Decode","Postdecode"]
  guard (!raw.isEmpty)
  let statements ← raw.mapM Local.lines
  return ⟨statements.flatten,env⟩

theorem state_eq (d : Decoded) (doc : XML.Element)
    (hdoc : Documents.document d.file = some doc)
    (hp : XML.page doc d.file d.encoding = Tables.page d.encoding)
    (ht : XML.passages doc d.encoding ["Decode","Postdecode"] =
      some (LocalSource.passages d.file)) : state d = Local.initial d := by
  simp [state,Local.initial,hdoc,hp,ht]

def executeBytes (d : Decoded) : Option (List Nat) := do
  let doc ← Documents.document d.file
  let [raw] ← XML.passages doc d.encoding ["Execute"] | none
  return raw.toList.map Char.toNat

theorem executeBytes_of_text (d : Decoded) (doc : XML.Element) (raw : String)
    (hdoc : Documents.document d.file = some doc)
    (ht : XML.passages doc d.encoding ["Execute"] = some [raw]) :
    executeBytes d = some (CheckedText.bytes raw) := by
  simp [executeBytes,hdoc,ht,CheckedText.bytes]

end BinaryLCM.ASL.DocumentInput

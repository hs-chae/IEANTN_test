import AslClosure.PhysicalSource
import AslClosure.StageInput

namespace AslClosure.Ports.Stage
open BinaryLCM.ASL
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

def procNode : {n : XML.Element // registry SharedDocument.tree0
    "aarch64/translation/translation/AArch64.FirstStageTranslate" = some n} := ⟨StageInput.node,by rfl⟩

/-- Preserve leading source text and then each linked name and its trailing text
in order, stopping immediately before the named next original call. -/
def beforeCall (next : String) : Option (List String) := do
  let ps ← XML.child procNode.val "pstext"
  let nodes ← XML.children ps
  let (leading,rest) := nodes.span (fun node => XML.content node != next)
  guard (!rest.isEmpty)
  let parts ← leading.mapM fun n => do return [← XML.characters 7 n, XML.trailing n]
  return XML.content ps :: parts.flatten

def modePieces : {xs : List String // beforeCall "AArch64.TranslationTableWalk" = some xs} :=
  ⟨StageInput.modePieces,by rfl⟩
def walkPieces : {xs : List String // beforeCall "IsFault" = some xs} :=
  ⟨StageInput.walkPieces,by rfl⟩

/-- Break XML text into lines without adding a separator at a markup boundary. -/
def splitPieces (parts : List String) : List String :=
  let push := fun (rows : List (List Char)) (c : Char) =>
    if c == '\n' then [] :: rows else
      match rows with
      | [] => [[c]]
      | current::previous => (c::current)::previous
  let reversed := parts.foldl (fun rows s => s.toList.foldl push rows) [[]]
  reversed.reverse.map (fun row => String.ofList row.reverse)

def modeLines : {xs : List String // splitPieces modePieces.val = xs} :=
  ⟨StageInput.mode,by decide +kernel⟩
def walkLines : {xs : List String // splitPieces walkPieces.val = xs} :=
  ⟨StageInput.walk,by decide +kernel⟩

end AslClosure.Ports.Stage

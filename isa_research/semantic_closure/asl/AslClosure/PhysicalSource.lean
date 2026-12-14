import AslClosure.PortInputs
import ASL.DecodeSharedDocument
import ASL.DecodeTexts
import ASL.Lexer
import Lean

namespace AslClosure.Ports
open BinaryLCM.ASL
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

/- Compare the newly opened raw fragment to the byte range in the literal
from the predecessor's own environment. This is an executable acquisition
check. The logical XML binding below is a separate kernel theorem. -/
open Lean Elab Command in
run_cmd do
  let getLiteral (n : Name) : CommandElabM String := do
    let some value := (← getConstInfo n).value? true | throwError "missing {n}"
    let .lit (.strVal s) := value | throwError "expected original string literal at {n}"
    return s
  let original ← getLiteral ``SharedDocument.raw0
  let fragment ← getLiteral ``Input.rawNode
  let .element _ _ _ _ start len _ := Input.node
  unless fragment.utf8ByteSize == len &&
      original.toUTF8.extract start (start+len) == fragment.toUTF8 do
    throwError "new physical port fragment differs from the archived raw bytes"

def registry (doc : XML.Element) (symbol : String) : Option XML.Element := do
  let groups ← XML.byTag doc "ps_section"
  let items ← groups.mapM (XML.byTag · "ps")
  XML.only (items.flatten.filter (fun p => XML.attr p "name" == some symbol &&
    XML.attr p "secttype" == some "Library"))

def header : XML.Element → String × List (String × String) × String × String × Nat × Nat
  | .element name attrs text tail pos size _ => (name,attrs,text,tail,pos,size)

def reopen (old expanded : XML.Element) : Option XML.Element := do
  guard (header old == header expanded && (XML.children old).isNone)
  return expanded

def physicalSection : Option String := do
  let old ← registry SharedDocument.tree0 "shared/functions/memory/_Mem"
  let ps ← reopen old Input.node
  XML.characters 8 (← XML.child ps "pstext")

theorem physical_bound : physicalSection = some Input.physical := by rfl
attribute [irreducible] physicalSection

inductive Order | little | big deriving BEq, DecidableEq

/-- Both complete hardware accessor signatures and the governing byte order. -/
def parsePort (raw : String) : Option Order := do
  let d := ["AddressDescriptor","desc",",","integer","size",",","AccessDescriptor","accdesc"]
  let ty := ["bits","(","8","*","size",")"]
  let mem := ["_Mem","["] ++ d ++ ["]"]
  guard (Lexer.lines raw == [(0,ty ++ mem ++ [";"]),(0,mem ++ ["="] ++ ty ++ ["value",";"])])
  let first :: second :: third :: tail := (raw.toList.splitOn '\n').map String.ofList | none
  guard (tail.take 8 == ["//","// The functions address the array using desc.paddress which supplies:",
    "// * A 52-bit physical address",
    "// * A single NS bit to select between Secure and Non-secure parts of the array.","//",
    "// The accdesc descriptor describes the access type: normal, exclusive, ordered, streaming,",
    "// etc and other parameters required to access the physical memory or for setting syndrome",
    "// register in the event of an external abort."])
  guard (first == "// These two _Mem[] accessors are the hardware operations which perform single-copy atomic," &&
    third == "// memory array of bytes.")
  match second with
  | "// aligned, little-endian memory accesses of size bytes from/to the underlying physical" => some .little
  | "// aligned, big-endian memory accesses of size bytes from/to the underlying physical" => some .big
  | _ => none

def portOrder : Option Order := physicalSection >>= parsePort
theorem port_little : portOrder = some .little := by
  rw [portOrder,physical_bound]
  decide +kernel

end AslClosure.Ports

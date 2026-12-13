import Std

namespace BinaryLCM.ASL

structure Guard where
  mask : Nat
  value : Nat
  negated : Bool
  deriving Repr, BEq

def Guard.accepts (g : Guard) (w : Nat) : Bool :=
  ((w &&& g.mask) == g.value) != g.negated

/-- XML condition syntax used by the selected tables: bit strings, wildcards,
    and whole-field inequality. An empty table cell is unconstrained. -/
def readPattern (high width : Nat) (spelling : String) : Option Guard := do
  guard (width > 0 && width ≤ high+1 && high < 32)
  let neg := spelling.toList.take 3 == ['!', '=', ' ']
  let bits := if neg then spelling.toList.drop 3 else spelling.toList
  let bits := if bits.isEmpty then List.replicate width 'x' else bits
  guard (bits.length == width)
  let (m,v) ← bits.foldlM (init := (0,0)) fun (m,v) c => do
    match c with
    | '0' => return (2*m+1, 2*v)
    | '1' => return (2*m+1, 2*v+1)
    | 'x' => return (2*m, 2*v)
    | _ => none
  return ⟨m <<< (high+1-width), v <<< (high+1-width), neg⟩

structure Row where
  name : String
  guards : List Guard

structure Field where
  name : String
  low : Nat
  width : Nat

structure Page where
  file : String
  guards : List Guard
  fields : List Field

structure Decoded where
  encoding : String
  file : String
  fields : List (String × Nat)
  deriving Repr, DecidableEq

def Decoded.get? (d : Decoded) (name : String) : Option Nat :=
  d.fields.lookup name

/-- All siblings are considered, including reserved rows. Ambiguous matches fail. -/
def selectRow (rows : List Row) (word : Nat) : Option String :=
  match rows.filter (fun row => row.guards.all (·.accepts word)) with
  | [row] => some row.name
  | _ => none

/-- The certificate covers the root, the group, the class table and the page diagram.
    All visited group routes have depth two. An absent table or page fails closed. -/
def decodeTables (children encodings : String → List Row) (page : String → Option Page)
    (word : Nat) : Option Decoded := do
  guard (word < 2^32)
  let group ← selectRow (children "root") word
  let iclass ← selectRow (children group) word
  let enc ← selectRow (encodings iclass) word
  let p ← page enc
  guard (p.guards.all (·.accepts word))
  return ⟨enc, p.file, p.fields.map (fun field =>
    (field.name, (word >>> field.low) % 2^field.width))⟩

end BinaryLCM.ASL

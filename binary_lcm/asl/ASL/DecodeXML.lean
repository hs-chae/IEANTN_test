import ASL.DecodeModel

namespace BinaryLCM.ASL.XML

/-- Node in a pinned XML document. Every opened node lists all children, in
    original order. Opaque descendants retain their header and raw byte span.
    Any requested traversal into an opaque node fails. -/
inductive Element
  | element (tag : String) (attrs : List (String × String)) (text tail : String)
      (start length : Nat) (children : Option (List Element))

def tag : Element → String | .element t _ _ _ _ _ _ => t
def attr (x : Element) (k : String) : Option String :=
  match x with | .element _ attrs _ _ _ _ _ => attrs.lookup k
def content : Element → String | .element _ _ s _ _ _ _ => s
def children : Element → Option (List Element) | .element _ _ _ _ _ _ xs => xs
def byTag (x : Element) (name : String) : Option (List Element) := do
  return (← children x).filter (fun e => tag e == name)

def only {α} : List α → Option α | [x] => some x | _ => none
def child (x : Element) (name : String) : Option Element := byTag x name >>= only

def digits (s : String) : Option Nat := do
  let cs := s.toList
  guard (!cs.isEmpty)
  cs.foldlM (init := 0) fun n c => do
    guard c.isDigit
    return n*10 + (c.toNat-48)

private def position (box : Element) : Option (Nat × Nat) := do
  return (← (attr box "hibit" >>= digits), ← digits ((attr box "width").getD "1"))

/-- Blank diagram cells denote free bits. Reserved-parenthesis recommendations
    are enforced at the page level for the 41 checked operands. -/
private def cellText (c : Element) : Option String := do
  let s := content c
  if s == "(1)" then return "1"
  if s == "(0)" then return "0"
  if s != "" then return s
  return String.ofList (List.replicate (← digits ((attr c "colspan").getD "1")) 'x')

private def diagramGuard (box : Element) : Option Guard := do
  let (h,w) ← position box
  let pattern ← (← byTag box "c").mapM cellText
  readPattern h w (String.join pattern)

private def effective (gs : List Guard) := gs.filter (fun g => g.mask != 0 || g.negated)

private def nameOf (e : Element) : Option String := (attr e "groupname").orElse (fun _ => attr e "iclass")

private def groupNode (index : Element) (group : String) : Option Element := do
  let root ← child index "hierarchy"
  if group == "root" then return root
  only ((← byTag root "node").filter (fun x => attr x "groupname" == some group))

def groupRows (doc : Element) (group : String) : Option (List Row) := do
  let nodes ← byTag (← groupNode doc group) "node"
  nodes.mapM fun n => do
    let pred ← child n "decode"
    return ⟨← nameOf n,effective (← (← byTag pred "box").mapM diagramGuard)⟩

structure Entry where
  row : Row
  file : Option String
  feature : Option String

def classEntries (doc : Element) (name : String) : Option (List Entry) := do
  let sec ← only ((← byTag doc "iclass_sect").filter (fun x => attr x "id" == some name))
  let boxes ← byTag (← child sec "regdiagram") "box"
  let table ← child sec "instructiontable"
  let headers ← byTag (← child table "thead") "tr"
  let fields := (← headers.mapM (fun r => byTag r "th")).flatten.filter
    (fun h => attr h "class" == some "bitfields")
  let positions ← fields.mapM fun th => do
    position (← only (boxes.filter (fun b => attr b "name" == some (content th))))
  let rows ← byTag (← child table "tbody") "tr"
  rows.mapM fun r => do
    let cols := (← byTag r "td").filter (fun c => attr c "class" == some "bitfield")
    guard (positions.length == cols.length)
    let gs ← (positions.zip cols).mapM (fun ((h,w),c) => readPattern h w (content c))
    return ⟨⟨← attr r "encname",effective gs⟩,attr r "iformfile",attr r "arch_version"⟩

def classRows (doc : Element) (name : String) : Option (List Row) := do
  return (← classEntries doc name).map (·.row)

/-- The table itself identifies both the source page and the availability guard.
    A selected extension-dependent row is outside this base-instruction certificate. -/
def fileFor (doc : Element) (name enc : String) : Option String := do
  let r ← only ((← classEntries doc name).filter (fun e => e.row.name == enc))
  guard r.feature.isNone
  r.file

def page (doc : Element) (file enc : String) : Option Page := do
  let classes ← byTag (← child doc "classes") "iclass"
  let pairs ← classes.mapM fun c => do
    return (← byTag c "encoding").map (fun e => (c,e))
  let (c,e) ← only (pairs.flatten.filter (fun (_,e) => attr e "name" == some enc))
  let boxes ← byTag (← child c "regdiagram") "box"
  let gs ← (boxes ++ (← byTag e "box")).mapM diagramGuard
  let fields ← (boxes.filter (fun b => (attr b "name").isSome)).mapM fun b => do
    let (hi,w) ← position b
    return Field.mk (← attr b "name") (hi+1-w) w
  return ⟨file,effective gs,fields⟩

def decode (index : Element) (document : String → Option Element) (word : Nat) :
    Option Decoded := do
  guard (word < 2^32)
  let g ← selectRow (← groupRows index "root") word
  let c ← selectRow (← groupRows index g) word
  let enc ← selectRow (← classRows index c) word
  let file ← fileFor index c enc
  let p ← page (← document file) file enc
  guard (p.guards.all (·.accepts word))
  return ⟨enc,p.file,p.fields.map (fun f => (f.name,(word >>> f.low) % 2^f.width))⟩

end BinaryLCM.ASL.XML

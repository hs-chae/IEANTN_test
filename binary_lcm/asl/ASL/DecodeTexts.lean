import ASL.DecodeXML

namespace BinaryLCM.ASL.XML

def trailing : Element → String | .element _ _ _ tail _ _ _ => tail

/-- XML mixed character content (element text followed by each child's own
content and its trailing characters). Unknown descendants and exhausted depth fail. -/
def characters : Nat → Element → Option String
  | 0, _ => none
  | k+1,x => do
    let parts ← (← children x).mapM (fun e => do return (← characters k e) ++ trailing e)
    return content x ++ String.join parts

private def sections (doc : Element) : Option (List Element) := do
  let secs ← byTag doc "ps_section"
  let ps ← secs.mapM (byTag · "ps")
  return (← ps.flatten.mapM (byTag · "pstext")).flatten

/-- The class-specific and page-wide pseudocode sections, in source order.
The chosen encoding must occur in exactly one class. No assembly alias is followed. -/
def passages (doc : Element) (enc : String) (kinds : List String) : Option (List String) := do
  let cs ← byTag (← child doc "classes") "iclass"
  let pairs ← cs.mapM fun c => do
    return (← byTag c "encoding").map (fun e => (c,e))
  let (c,_) ← only (pairs.flatten.filter (fun (_,e) => attr e "name" == some enc))
  let ps := (← sections c) ++ (← sections doc)
  let picked := ps.filter (fun p => (attr p "section").any kinds.contains)
  picked.mapM (characters 8)

/-- Resolve a Library pseudocode name uniquely over every registry sibling. -/
def sharedBody (doc : Element) (name : String) : Option String := do
  let groups ← byTag doc "ps_section"
  let items ← groups.mapM (byTag · "ps")
  let ps ← only (items.flatten.filter (fun p => attr p "name" == some name &&
    attr p "secttype" == some "Library"))
  characters 8 (← child ps "pstext")

end BinaryLCM.ASL.XML

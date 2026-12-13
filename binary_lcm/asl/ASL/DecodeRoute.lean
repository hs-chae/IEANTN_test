import ASL.Decode
import ASL.DecodeXML

namespace BinaryLCM.ASL

/-- A finite route certificate may cache a complete XML table. Each premise
equates the *whole* table, including the siblings that do not match this word. -/
theorem route_sound (index : XML.Element) (document : String → Option XML.Element)
    (word : Nat) (g c enc file : String) (doc : XML.Element)
    (small : word < 2^32)
    (root : XML.groupRows index "root" = some (Tables.children "root"))
    (getGroup : selectRow (Tables.children "root") word = some g)
    (group : XML.groupRows index g = some (Tables.children g))
    (getClass : selectRow (Tables.children g) word = some c)
    (table : XML.classRows index c = some (Tables.encodings c))
    (getEncoding : selectRow (Tables.encodings c) word = some enc)
    (getFile : XML.fileFor index c enc = some file)
    (getDoc : document file = some doc)
    (getPage : XML.page doc file enc = Tables.page enc) :
    XML.decode index document word = decode word := by
  simp [XML.decode, decode, decodeTables, small, root, getGroup, group, getClass,
    table, getEncoding, getFile, getDoc, getPage]

end BinaryLCM.ASL

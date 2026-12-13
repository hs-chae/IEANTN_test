import Std

namespace BinaryLCM.ASL.Lexer

private def flush (buf : List Char) (out : List String) :=
  if buf.isEmpty then out else String.ofList buf.reverse :: out

private def scan : List Char → List Char → List String → List String
  | [], buf, out => (flush buf out).reverse
  | c :: cs, buf, out =>
    if c.isAlphanum || c == '.' || c == '_' || c == '\'' then scan cs (c :: buf) out
    else if c == ' ' then scan cs [] (flush buf out)
    else scan cs [] (String.singleton c :: flush buf out)

abbrev Tokens := List String
abbrev Line := Nat × Tokens

private def beforeComment : List Char → List Char
  | '/' :: '/' :: _ => []
  | c :: cs => c :: beforeComment cs
  | [] => []

/-- Complete physical lines, including comments. Tabs in code are rejected by the
fragment lexer. EOF may terminate the last line. -/
def lexLines (raw : List (List Char)) : List Line :=
  raw.filterMap fun s => Id.run do
    let s := beforeComment s
    let t := scan s [] []
    return if t.isEmpty then none else some ((s.takeWhile (· == ' ')).length, t)

def lines (src : String) : List Line := lexLines (src.toList.splitOn '\n')

/-- Complete ASCII XML character data, including line separators. -/
def bytes (raw : List Nat) : Option (List Line) := do
  guard (raw.all (· < 128))
  return lexLines ((raw.splitOn 10).map (List.map Char.ofNat))

/-- Decimal grammar, executable by kernel reduction on the ASCII token. -/
def decimal (s : String) : Option Nat := do
  let ds := s.toList
  guard (!ds.isEmpty)
  ds.foldlM (init := 0) fun n c => do
    guard (c.isDigit)
    return n * 10 + (c.toNat - '0'.toNat)

def literal (s : String) : Option (Nat × Nat) := do
  let '\'' :: rest := s.toList | none
  let '\'' :: rev := rest.reverse | none
  guard (!rev.isEmpty)
  let mut value := 0
  for c in rev.reverse do
    guard (c == '0' || c == '1')
    value := 2 * value + (if c == '1' then 1 else 0)
  return (rev.length, value)

end BinaryLCM.ASL.Lexer

import Std

/-! A reader for the subset of the ACL2 concrete syntax used by the external definitions.
    A quoted string is opaque, including parentheses and semicolons in documentation. -/
namespace BinaryLCM.LanguageReference.Arithmetic
inductive SExpr where
  | a (name : String)
  | l (items : List SExpr)
  deriving BEq, Repr, Inhabited

namespace SExpr
private def emit (b : List Char) (ts : List String) :=
  if b.isEmpty then ts else String.ofList b.reverse :: ts

private inductive Mode | normal | comment | quoted | escape

private def lex : List Char → Mode → List Char → List String → Option (List String)
  | [], .normal, buf, out | [], .comment, buf, out => some (emit buf out).reverse
  | [], _, _, _ => none
  | c :: cs, .comment, _, out =>
      lex cs (if c == '\n' then .normal else .comment) [] out
  | c :: cs, .escape, buf, out => lex cs .quoted (c :: buf) out
  | c :: cs, .quoted, buf, out =>
      if c == '"' then lex cs .normal [] (String.ofList ((c :: buf).reverse) :: out)
      else lex cs (if c == '\\' then .escape else .quoted) (c :: buf) out
  | c :: cs, .normal, buf, out =>
      if c.isWhitespace then lex cs .normal [] (emit buf out)
      else if c == ';' then lex cs .comment [] (emit buf out)
      else if c == '"' then lex cs .quoted [c] (emit buf out)
      else if c == '(' || c == ')' then lex cs .normal [] (String.singleton c :: emit buf out)
      else lex cs .normal (c :: buf) out

private def step (stack : List (List SExpr)) (token : String) : Option (List (List SExpr)) :=
  match token, stack with
  | "(", current => some ([] :: current)
  | ")", x :: y :: rest => some ((.l x.reverse :: y) :: rest)
  | ")", _ => none
  | t, x :: rest => some ((.a t :: x) :: rest)
  | _, [] => none

def lexChunk (source : String) : Option (List String) := do
  guard (source.endsWith "\n")
  lex source.toList .normal [] []

/-- A physical group of complete newline-terminated lines. Multi-line double quoted
    forms must stay in one group, or the lexical certificate fails. -/
structure Chunk where
  source : String
  words : List String
  lexical : lexChunk source = some words

def parseTokens (ts : List String) : Option SExpr := do
  let [[form]] ← ts.foldlM step [[]] | none
  return form

def read (xs : List Chunk) : Option SExpr := parseTokens (xs.flatMap Chunk.words)

def readRaw (xs : List String) : Option SExpr := do
  let groups ← xs.mapM lexChunk
  parseTokens groups.flatten

theorem read_corresponds (xs : List Chunk) :
    readRaw (xs.map Chunk.source) = read xs := by
  have h : (xs.map Chunk.source).mapM lexChunk = some (xs.map Chunk.words) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, x.lexical, ih]
  simp [readRaw, h, read, List.flatMap_def]

def app (f : String) : SExpr → Option (List SExpr)
  | .l (.a g :: xs) => if f == g then some xs else none
  | _ => none

def definition (name : String) (raw : List Chunk) : Option (List SExpr) := do
  let .l (.a "define" :: .a actual :: rest) ← read raw | none
  guard (actual == name)
  return rest

private def white : List Char → List Char → List String → List String
  | [], word, out => (emit word out).reverse
  | c::cs, word, out => if c.isWhitespace then white cs [] (emit word out)
                         else white cs (c::word) out

def tokens (raw : String) : List String := white raw.toList [] []

private def matchKey : Nat → SExpr → SExpr → Bool
  | 0, _, _ => false
  | _+1, .a "-", _ => true
  | _+1, .a x, .a y => x == y
  | n+1, .l xs, .l ys => xs.length == ys.length && (xs.zip ys).all (fun (x,y) => matchKey n x y)
  | _, _, _ => false

/-- Once a matching guarded row fails, later rows for that typed key must lead to the
    catch-all error. This checks the actual remaining table before allowing the client to
    interpret a failed divisor/width guard as absence of a normal result. -/
private def errorTail (key : SExpr) : List SExpr → Bool
  | [] => false
  | (.l (pat :: body)) :: tail =>
    if matchKey 4 pat key then
      match pat,body with
      | .a "-", [.l (.a "ev_error" :: _)] => true
      | _,_ => false
    else errorTail key tail
  | _ => false

/-- ACL2's ordered three-way multicase specialized to shallow typed keys.
    An unsupported earlier matching body, an overlapping alternative after a guarded
    match, or a missing default error in that case prevents validation. -/
def choose (key : SExpr) : List SExpr → Option (List SExpr)
  | [] => none
  | (.l (pattern :: rhs)) :: rest => do
    if matchKey 4 pattern key then
      if let .a ":when" :: _ := rhs then guard (errorTail key rest)
      return rhs
    choose key rest
  | _ => none

end SExpr
end BinaryLCM.LanguageReference.Arithmetic

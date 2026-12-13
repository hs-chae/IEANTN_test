import ASLLang.ControlInputs

namespace BinaryLCM.LanguageReference.Lisp
open BinaryLCM.LanguageReference.ControlInput
set_option maxRecDepth 110000
set_option maxHeartbeats 10000000

open BinaryLCM.LanguageReference.Arithmetic
abbrev Tree := SExpr

def flattenAt : Nat → Tree → Option (List String)
  | 0, _ => none
  | _+1, .a x => some [x]
  | n+1, .l xs => return "(" :: (← xs.mapM (flattenAt n)).flatten ++ [")"]

def flatten := flattenAt 64

private def args (source : List SExpr.Chunk) (kind name : String) : Option (List Tree) := do
  let .l (.a k :: .a n :: xs) ← SExpr.read source | none
  guard (k == kind && n == name)
  return xs

private def executable (source : List SExpr.Chunk) (name : String) : Option Tree := do
  let xs ← args source "define" name
  let bodies := xs.filter fun t =>
    match t with | .l (.a "b*" :: _) => true | _ => false
  let [b] := bodies | none
  return b

private def pairs : List Tree → Option (List (String × Tree))
  | [] => some []
  | .a k :: expr :: xs => return (k,expr) :: (← pairs xs)
  | _ => none

private def tagged (list : List (String × Tree)) (key : String) : Option (List String) := do
  let [(_,v)] := list.filter (fun kv => kv.1 == key) | none
  flatten v

structure View where
  passClause : List String
  seqClause : List String
  condClause : List String
  blockClause : List String
  pushClause : List String
  popClause : List String
  binderClause : List String
  tailClause : List String
  deriving DecidableEq

private def tokenList (s : String) := (s.toList.splitOn ' ').map String.ofList

def stmtCases : Option (List (String × Tree)) := do
  let .l [.a "b*", bindings, .l (.a "stmt_desc-case" :: .a "s" :: clauses)] ←
    executable stmtDefinition "eval_stmt" | none
  guard ((← flatten bindings) == tokenList "( ( pos ( stmt->pos_start s ) ) ( s ( stmt->desc s ) ) )")
  pairs clauses

def binder : Option (List String) := do
  let xs ← args binderDefinition "acl2::def-b*-binder" "evs"
  let [.a ":body", .a "`", value] := xs.dropWhile (fun x => match x with | .a k => k != ":body" | .l _ => true) | none
  return "`" :: (← flatten value)

def release : Option View := do
  let ts ← stmtCases
  return ⟨← tagged ts ":s_pass", ← tagged ts ":s_seq", ← tagged ts ":s_cond",
    ← flatten (← executable blockDefinition "eval_block"), ← flatten (← executable pushDefinition "push_scope"),
    ← flatten (← executable popDefinition "pop_scope"), ← binder, ← flatten (← SExpr.read tailDefinition)⟩

def expected : View := ⟨passWords,seqWords,condWords,blockWords,pushWords,popWords,
  bindSeqWords,tailcallWords⟩

theorem selected : release = some expected := by decide +kernel
end BinaryLCM.LanguageReference.Lisp

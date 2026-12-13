import SemanticFPInput.Procedures
import Lean
import Mathlib.Data.Rat.Floor

namespace SemanticFP.Procedure

open Lean in
macro "tokens!" s:str : term => do
  let words := s.getString.splitOn " "
  let items : Array (TSyntax `term) := words.toArray.map fun w => ⟨(Syntax.mkStrLit w).raw⟩
  `([$[$items],*])

abbrev Row := Nat × List String
abbrev Reader := StateT (List Row) Option

/-- Match the complete token sequence; each '?' returns exactly one original token. -/
def matchTokens : List String → List String → Option (List String)
  | [], [] => some []
  | k :: ks, t :: ts => do
    if k = "?" then return t :: (← matchTokens ks ts)
    if k = t then matchTokens ks ts else none
  | _,_ => none

def ensure : Bool → Option Unit
  | true => some ()
  | false => none

def takeRow (indent : Nat) (shape : List String) : Reader (List String) := fun rows => do
  let (depth,tokens) :: rest := rows | none
  ensure (depth == indent)
  let values ← matchTokens shape tokens
  return (values, rest)

def expect (indent : Nat) (shape : List String) : Reader Unit := do
  let values ← takeRow indent shape
  if values.isEmpty then pure () else failure

def one (indent : Nat) (shape : List String) : Reader String := do
  let [val] ← takeRow indent shape | failure
  return val

def liftValue (v : Option α) : Reader α := fun s => v.map fun a => (a,s)
def nat (s : String) : Reader Nat := liftValue s.toNat?
def bit : String → Reader Bool
  | "'0'" => pure false | "'1'" => pure true | _ => failure

def skipUntaken (indent : Nat) : Reader Unit := fun s =>
  some ((), s.dropWhile fun r => r.1 > indent)

def readAll (reader : Reader α) (rows : List Row) : Option α := do
  let (a,rest) ← reader.run rows
  ensure rest.isEmpty
  return a

end SemanticFP.Procedure

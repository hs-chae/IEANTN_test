import AslClosure.TableWalk

namespace AslClosure.Ports.Tables
open BinaryLCM.ASL BinaryLCM.Reference
set_option maxRecDepth 42000

open Lean Elab Command in
run_cmd do
  let some value := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := value | throwError "missing original literal"
  let (a,b) := FlagInputs.walkSpan
  unless raw.toUTF8.extract a b == FlagInputs.walkRaw.toUTF8 do throwError "table walker mismatch"
  let some src := Stage.Syntax.archiveCharacters FlagInputs.walkRaw | throwError "invalid table walker"
  let mut rest := src.splitOn "\n"
  for row in FlagInputs.attrRows do
    let i := rest.findIdx (· == row)
    unless i < rest.length do throwError "descriptor attribute statement missing or out of order"
    rest := rest.drop (i+1)

private def range (name : String) (width : Nat) (row : Lexer.Line) : Option Nat := do
  let [lhs,"=","desc","<",hi,":",lo,">",";"] := row.2 | none
  let low ← Lexer.decimal lo
  guard (lhs == name && (← Lexer.decimal hi) + 1 == low + width)
  return low

def attrLayout : Option (Nat × Nat × Nat) := do
  let [sh,memattr,call] := FlagInputs.attrRows.flatMap Lexer.lines | none
  let ["result.addrdesc.memattrs","=","AArch64.S1AttrDecode","(","sh",",","memattr","<",hi,":",lo,">",",","acctype",")",";"] := call.2 | none
  let low ← Lexer.decimal lo
  guard ((← Lexer.decimal hi) + 1 == low + 3)
  return (← range "sh" 2 sh,← range "memattr" 4 memattr,low)

theorem attrs_bound : attrLayout = some (8,2,0) := by decide +kernel

def attrFields (word : BitVec 64) : Option (BitVec 3 × BitVec 2) := do
  let (sh,memattr,idx) ← attrLayout
  return ((word.extractLsb' memattr 4).extractLsb' idx 3,word.extractLsb' sh 2)

theorem word_zero : attrFields 0 = some (0,0) := by rw [attrFields,attrs_bound]; rfl

theorem page_attributes (m : Memory) (k : Page) (a : Address) (p : a.toNat / 4096 = k.number)
    (lookup : Memory.Access := .read) :
    (walk m a lookup).bind (fun d => attrFields d.leafWord) = some (0,0) := by
  obtain ⟨t,ht⟩ : ∃ t, walk m a lookup = some t := ⟨_,reached m k a p lookup⟩
  have words := physical_reads m k a p lookup
  simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at words
  rw [ht,Option.bind_some,words.2.2.2,attrFields,attrs_bound]
  cases k <;> decide +kernel

end AslClosure.Ports.Tables

/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.Lexer
import ASL.ParserCertificates

/-! Typed straight-line ASLv0 fragment for integer addition with flags. A typed stage can
only read the locals in scope. The parser consumes every line and all its tokens. -/
namespace BinaryLCM.ASL.Carry
open Lexer

inductive Mode | unsigned | signed deriving DecidableEq
inductive Arg | x | y | carry deriving DecidableEq
inductive WordVar | input (a : Arg) | result deriving DecidableEq
inductive SumVar | unsigned | signed deriving DecidableEq
structure Read (α : Type) where
  mode : Mode
  var : α
  deriving DecidableEq
structure Sum where
  left : Read Arg
  middle : Read Arg
  right : Read Arg
  deriving DecidableEq
inductive Predicate | zero (w : WordVar) | equal (a : Read WordVar) (sum : SumVar) deriving DecidableEq
structure Choose where
  predicate : Predicate
  yes : Bool
  no : Bool
  deriving DecidableEq
structure Code where
  unsigned : Sum
  signed : Sum
  slice : SumVar
  z : Choose
  c : Choose
  v : Choose
  deriving DecidableEq

private def mode : String → Option Mode | "UInt" => some .unsigned | "SInt" => some .signed | _ => none
private def arg : String → Option Arg | "x" => some .x | "y" => some .y | "carry_in" => some .carry | _ => none
private def word : String → Option WordVar | "result" => some .result | s => (arg s).map .input
private def sumVar : String → Option SumVar
  | "unsigned_sum" => some .unsigned | "signed_sum" => some .signed | _ => none
private def bit : String → Option Bool | "'1'" => some true | "'0'" => some false | _ => none

private def parseSum (name : String) (ts : Tokens) : Option Sum := do
  let ["integer", n, "=", a, "(", x, ")", "+", b, "(", y, ")", "+", c, "(", z, ")", ";"] := ts | none
  guard (name == n)
  return ⟨⟨← mode a, ← arg x⟩, ⟨← mode b, ← arg y⟩, ⟨← mode c, ← arg z⟩⟩

private def pred : Tokens → Option Predicate
  | ["IsZero", "(", x, ")"] => return .zero (← word x)
  | [cast, "(", x, ")", "=", "=", s] => return .equal ⟨← mode cast, ← word x⟩ (← sumVar s)
  | _ => none

private def choose (name : String) (ts : Tokens) : Option Choose := do
  let "bit" :: n :: "=" :: "if" :: rest := ts | none
  guard (n == name)
  let (test, tail) := rest.span (· != "then")
  let ["then", a, "else", b, ";"] := tail | none
  return ⟨← pred test, ← bit a, ← bit b⟩

def parse (raw : String) : Option Code := do
  let [(0, head), (4, u), (4, s), (4, r), (4, n), (4, z), (4, c), (4, v), (4, ret)] := lines raw | none
  guard (head == ["(","bits","(","N",")",",","bits","(","4",")",")","AddWithCarry","(",
    "bits","(","N",")","x",",","bits","(","N",")","y",",","bit","carry_in",")"])
  let ["bits","(","N",")","result","=",i,"<","N","-","1",":","0",">",";"] := r | none
  guard (n == ["bit","n","=","result","<","N","-","1",">",";"])
  guard (ret == ["return","(","result",",","n",":","z",":","c",":","v",")",";"])
  return ⟨← parseSum "unsigned_sum" u, ← parseSum "signed_sum" s, ← sumVar i,
    ← choose "z" z, ← choose "c" c, ← choose "v" v⟩

def code : Code :=
  ⟨⟨⟨.unsigned, .x⟩, ⟨.unsigned, .y⟩, ⟨.unsigned, .carry⟩⟩,
   ⟨⟨.signed, .x⟩, ⟨.signed, .y⟩, ⟨.unsigned, .carry⟩⟩, .unsigned,
   ⟨.zero .result, true, false⟩, ⟨.equal ⟨.unsigned, .result⟩ .unsigned, false, true⟩,
   ⟨.equal ⟨.signed, .result⟩ .signed, false, true⟩⟩

/-- The chosen overload of `Replicate` is declared primitive in the release. Check both
full library declarations to disambiguate the explicit-width overloads used by `IsZero`. -/
def parseZero (isZero zeros replicate : String) : Option Bool := do
  guard (lines isZero == [(0,["boolean","IsZero","(","bits","(","N",")","x",")"]),
    (4,["return","x","=","=","Zeros","(","N",")",";"])])
  let [(0, h), (4, body), (0, other), (4, otherBody)] := lines zeros | none
  guard (h == ["bits","(","N",")","Zeros","(","integer","N",")"])
  let ["return","Replicate","(",b,",","N",")",";"] := body | none
  guard (other == ["bits","(","N",")","Zeros","(",")"] && otherBody == ["return","Zeros","(","N",")",";"])
  guard (lines replicate == [(0,["bits","(","N",")","Replicate","(","bits","(","M",")","x",")"]),
    (4,["assert","N","MOD","M","=","=","0",";"]),
    (4,["return","Replicate","(","x",",","N","DIV","M",")",";"]),
    (0,["bits","(","M","*","N",")","Replicate","(","bits","(","M",")","x",",","integer","N",")",";"])])
  bit b

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem source : parse Inputs.addWithCarry = some code := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem zero_source : parseZero Inputs.isZero Inputs.zeros Inputs.replicate = some false := by decide +kernel

end BinaryLCM.ASL.Carry

/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.Language

namespace BinaryLCM.ASL.IntegerReader

inductive Name | uint | sint deriving DecidableEq

def Name.spelling : Name → String | .uint => "UInt" | .sint => "SInt"
def Index.spelling : Index → String | .iteration => "i" | .last => "N-1"
def Atom.spelling : Atom → String
  | .zero => "0" | .result => "result" | .twoPowIndex => "2^i" | .twoPowWidth => "2^N"
def Expr.spelling : Expr → String
  | .atom a => a.spelling
  | .plus a b => a.spelling ++ " + " ++ b.spelling
  | .minus a b => a.spelling ++ " - " ++ b.spelling

def Action.spelling : Action → String
  | .assign e => "result = " ++ e.spelling ++ ";"
  | .whenOne i e => "if x<" ++ i.spelling ++ "> == '1' then result = " ++ e.spelling ++ ";"

def Stmt.lines : Stmt → List String
  | .action a => ["    " ++ a.spelling]
  | .forBits a => ["    for i = 0 to N-1", "        " ++ a.spelling]

def Program.lines (p : Program) (f : Name) : List String :=
  ["integer " ++ f.spelling ++ "(bits(N) x)", "    result = 0;"] ++
    p.body.flatMap Stmt.lines ++ ["    return result;"]

private def beforeComment : List Char → List Char
  | '/' :: '/' :: _ => []
  | c :: cs => c :: beforeComment cs
  | [] => []

/-- Accept full-line or trailing ASL `//` comments and empty lines. Preserve all indentation
and intra-line characters. This subgrammar admits no strings containing `//`. -/
def significantLines (raw : String) : List String :=
  ((raw.toList.splitOn '\n').map fun line =>
    String.ofList (((beforeComment line).reverse.dropWhile Char.isWhitespace).reverse)).filter
      fun line => !line.isEmpty

private def atoms : List Atom := [.result, .twoPowIndex, .twoPowWidth, .zero]
private def exprs : List Expr := atoms.map .atom ++ atoms.flatMap fun a =>
  atoms.flatMap fun b => [.plus a b, .minus a b]
private def actions : List Action := exprs.flatMap fun e =>
  [.assign e, .whenOne .iteration e, .whenOne .last e]

private def parseBlock : List String → Option (List Stmt)
  | [] => some []
  | l :: rest => do
    if l == "    for i = 0 to N-1" then
      match rest with
      | body :: tail =>
        let a ← actions.find? fun a => body == "        " ++ a.spelling
        return .forBits a :: (← parseBlock tail)
      | [] => none
    else
      let a ← actions.find? fun a => l == "    " ++ a.spelling
      return .action a :: (← parseBlock rest)

/-- Decode the finite atomic-statement grammar and recursive block structure.
Missing indentation, an unconsumed line or an unrecognized expression fails. -/
def parse (raw : String) (name : Name) : Option Program := do
  let head :: init :: lines := significantLines raw | none
  guard (head == "integer " ++ name.spelling ++ "(bits(N) x)" && init == "    result = 0;")
  guard (lines.getLast? == some "    return result;")
  return ⟨← parseBlock lines.dropLast⟩

/-- Check both the deterministic parse and the complete concrete spelling of the certificate. -/
def Source (raw : String) (name : Name) (p : Program) : Prop :=
  parse raw name = some p ∧ significantLines raw = p.lines name
instance {raw name p} : Decidable (Source raw name p) := inferInstanceAs (Decidable (_ ∧ _))

theorem source_functional {raw name a b} (ha : Source raw name a) (hb : Source raw name b) : a = b :=
  Option.some.inj (ha.1.symm.trans hb.1)

def addBit : Action := .whenOne .iteration (.plus .result .twoPowIndex)
def subtractSign : Action := .whenOne .last (.minus .result .twoPowWidth)
def uintProgram : Program := ⟨[.forBits addBit]⟩
def sintProgram : Program := ⟨[.forBits addBit, .action subtractSign]⟩

/-- The function header binds its bitvector argument and width, initializes `result` to
zero and returns that local. The intermediate state obeys `BlockStep`. -/
def Evaluates (raw : String) (name : Name) (x : BitVec (Width k)) (v : Int) : Prop :=
  ∃ p : Program, Source raw name p ∧ BlockStep x p.body 0 v

end BinaryLCM.ASL.IntegerReader

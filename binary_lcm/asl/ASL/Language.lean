/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import Std

/-! Typed, layout-sensitive ASLv0 subgrammar for the integer readers. The only mutable
local is the integer `result`. Widths are positive; `i` exists only inside the loop.
An index outside its lexical scope or the bitvector bounds fails. -/
namespace BinaryLCM.ASL.IntegerReader

inductive Index | iteration | last deriving DecidableEq
inductive Atom | zero | result | twoPowIndex | twoPowWidth deriving DecidableEq
inductive Expr | atom (a : Atom) | plus (a b : Atom) | minus (a b : Atom) deriving DecidableEq
inductive Action | assign (value : Expr) | whenOne (index : Index) (value : Expr) deriving DecidableEq
inductive Stmt | action (body : Action) | forBits (body : Action) deriving DecidableEq
structure Program where
  body : List Stmt
  deriving DecidableEq

abbrev Width (k : Nat) := k + 1

def Atom.eval (n : Nat) (i : Option Nat) (r : Int) : Atom → Option Int
  | .zero => some 0
  | .result => some r
  | .twoPowIndex => i.map fun j => (2 : Int)^j
  | .twoPowWidth => some (2^n)

def Expr.eval (n : Nat) (i : Option Nat) (r : Int) : Expr → Option Int
  | .atom a => a.eval n i r
  | .plus a b => return (← a.eval n i r) + (← b.eval n i r)
  | .minus a b => return (← a.eval n i r) - (← b.eval n i r)

def Index.read {k : Nat} (x : BitVec (Width k)) (i : Option Nat) (j : Index) : Option Bool := do
  let index ← match j with | .iteration => i | .last => some k
  guard (index < Width k)
  pure (x.getLsbD index)

def Action.eval {k : Nat} (x : BitVec (Width k)) (i : Option Nat) (r : Int) : Action → Option Int
  | .assign e => e.eval (Width k) i r
  | .whenOne j e => do
    if ← j.read x i then e.eval (Width k) i r else pure r

/-- Perform `length` iterations in *ascending* order. -/
def iterate {k : Nat} (x : BitVec (Width k)) (a : Action) (start : Int) : Nat → Option Int
  | 0 => some start
  | j+1 => do let r ← iterate x a start j; a.eval x (some j) r

def Stmt.eval {k : Nat} (x : BitVec (Width k)) (r : Int) : Stmt → Option Int
  | .action a => a.eval x none r
  | .forBits a => iterate x a r (Width k)

/-- Big-step rules for individual statements and loops, independent of the executable iterator. -/
inductive ActionStep {k : Nat} (x : BitVec (Width k)) (i : Option Nat) : Action → Int → Int → Prop
  | assign (h : e.eval (Width k) i r = some v) : ActionStep x i (.assign e) r v
  | yes (guard : j.read x i = some true) (h : e.eval (Width k) i r = some v) :
      ActionStep x i (.whenOne j e) r v
  | no (guard : j.read x i = some false) : ActionStep x i (.whenOne j e) r r

inductive LoopStep {k : Nat} (x : BitVec (Width k)) (a : Action) (r : Int) : Nat → Int → Prop
  | zero : LoopStep x a r 0 r
  | succ (previous : LoopStep x a r j s) (step : ActionStep x (some j) a s t) :
      LoopStep x a r (j+1) t

inductive StmtStep {k : Nat} (x : BitVec (Width k)) : Stmt → Int → Int → Prop
  | action (h : ActionStep x none a r s) : StmtStep x (.action a) r s
  | forBits (h : LoopStep x a r (Width k) s) : StmtStep x (.forBits a) r s

inductive BlockStep {k : Nat} (x : BitVec (Width k)) : List Stmt → Int → Int → Prop
  | nil : BlockStep x [] r r
  | cons (first : StmtStep x a r s) (rest : BlockStep x as s t) : BlockStep x (a::as) r t

theorem action_iff {x : BitVec (Width k)} {a : Action} :
    a.eval x i r = some s ↔ ActionStep x i a r s := by
  constructor
  · cases a with
    | assign e => exact ActionStep.assign
    | whenOne j e =>
      cases h : j.read x i with
      | none => simp [Action.eval, h]
      | some b =>
        cases b with
        | false => simp [Action.eval, h]; rintro rfl; exact .no h
        | true => intro he; exact .yes h (by simpa [Action.eval, h] using he)
  · intro h
    cases h with
    | assign h => exact h
    | yes g h => simpa [Action.eval, g] using h
    | no g => simp [Action.eval, g]

theorem iterate_iff {x : BitVec (Width k)} {a : Action} {r j t} :
    iterate x a r j = some t ↔ LoopStep x a r j t := by
  constructor
  · induction j generalizing t with
    | zero => simp [iterate]; rintro rfl; exact .zero
    | succ j ih =>
      cases h : iterate x a r j with
      | none => simp [iterate, h]
      | some s => intro hu; exact .succ (ih h) (action_iff.mp (by simpa [iterate, h] using hu))
  · intro h
    induction h with
    | zero => rfl
    | succ _ hs ih => simpa [iterate, ih] using action_iff.mpr hs

theorem stmt_iff {x : BitVec (Width k)} {a : Stmt} :
    a.eval x r = some s ↔ StmtStep x a r s := by
  constructor
  · cases a with
    | action a => exact fun h => .action (action_iff.mp h)
    | forBits a => exact fun h => .forBits (iterate_iff.mp h)
  · intro h
    cases h with
    | action h => exact action_iff.mpr h
    | forBits h => exact iterate_iff.mpr h

def runBlock {k : Nat} (x : BitVec (Width k)) (r : Int) : List Stmt → Option Int
  | [] => some r
  | a :: rest => do let s ← a.eval x r; runBlock x s rest

theorem block_iff {x : BitVec (Width k)} {as : List Stmt} {r t} :
    runBlock x r as = some t ↔ BlockStep x as r t := by
  constructor
  · induction as generalizing r with
    | nil => simp [runBlock]; rintro rfl; exact .nil
    | cons a rest ih =>
      cases h : a.eval x r with
      | none => simp [runBlock, h]
      | some s => intro ht; exact .cons (stmt_iff.mp h) (ih (by simpa [runBlock, h] using ht))
  · intro h
    induction h with
    | nil => rfl
    | cons hs _ ih => simpa [runBlock, stmt_iff.mpr hs] using ih

end BinaryLCM.ASL.IntegerReader

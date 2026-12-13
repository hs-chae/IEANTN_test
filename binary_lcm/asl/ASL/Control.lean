import Mathlib.Tactic.Eval
import Lean.Elab.Deriving.ToExpr
import ASL.Lexer
import ASL.ControlSource
import Arm64.Trusted.ISA.Eval

/-! ASLv0 control-flow subgrammar. Parsing and case/if evaluation happen in Lean.
The input strings are the complete XML text nodes. Whitespace determines block
structure, and comments end at the next line. Only the admitted types, layouts
and expressions have interpretations. -/
namespace BinaryLCM.ASL.Control

open BinaryLCM.ASL.Lexer

inductive Value
  | bits (width value : Nat)
  | cond
  | slice (hi lo : Nat)
  | flag (key : String)
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

private def value : Tokens → Option Value
  | ["cond"] => some .cond
  | [s] => if ["PSTATE.N", "PSTATE.Z", "PSTATE.C", "PSTATE.V"].contains s then some (.flag s)
           else (literal s).map fun (n,v) => .bits n v
  | ["cond", "<", a, ">"] => do let i ← (a.toList.foldlM (fun (v : Nat) c => if c.isDigit then some (10*v + (c.toNat - 48)) else none) 0); guard (i < 4); pure (.slice i i)
  | ["cond", "<", a, ":", b, ">"] => do
    let i ← (a.toList.foldlM (fun (v : Nat) c => if c.isDigit then some (10*v + (c.toNat - 48)) else none) 0); let j ← (b.toList.foldlM (fun (v : Nat) c => if c.isDigit then some (10*v + (c.toNat - 48)) else none) 0); guard (j ≤ i && i < 4); pure (.slice i j)
  | _ => none

private def splitAtToken (ts : Tokens) (op : String) : Option (Tokens × Tokens) := do
  let (a, b) := ts.span (· != op)
  let _ :: r := b | none
  return (a, r)

inductive Pred
  | yes | var | eq (neg : Bool) (a b : Value) | conj (a b : Pred) | neg (p : Pred)
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

private def comparison (ts : Tokens) : Option Pred := do
  if ts == ["TRUE"] then return .yes
  if ts == ["result"] then return .var
  if ts == ["!", "result"] then return .neg .var
  let neg := ts.contains "!"
  let (a, rhs) ← splitAtToken ts (if neg then "!" else "=")
  let "=" :: b := rhs | none
  return .eq neg (← value a) (← value b)

private def predicate (ts : Tokens) : Option Pred := do
  let ts ← if ts.head? == some "(" then do
    guard (ts.getLast? == some ")"); pure (ts.drop 1 |>.dropLast)
    else pure ts
  if !ts.contains "&" then return ← comparison ts
  let (a, rhs) ← splitAtToken ts "&"
  let "&" :: b := rhs | none
  return .conj (← comparison a) (← comparison b)

structure Procedure where
  selector : Value
  cases : List (Nat × Nat × Pred)
  guardExpr : Pred
  update : Pred
  deriving DecidableEq, Inhabited, Lean.ToExpr

private def assignment (ts : Tokens) : Option Pred := do
  let "result" :: "=" :: rhs := ts | none
  guard (rhs.getLast? == some ";")
  predicate rhs.dropLast

private def arm (l : Line) : Option (Nat × Nat × Pred) := do
  let (8, "when" :: label :: rhs) := l | none
  let (w,n) ← literal label
  return (w, n, ← assignment rhs)

def parse (src : String) : Option Procedure := do
  let (0, ["boolean","ConditionHolds","(","bits","(","4",")","cond",")"]) ::
      (4, "case" :: sel) :: rest := lines src | none
  guard (sel.getLast? == some "of")
  let selector ← value sel.dropLast
  let (arms, tail) := rest.span (fun l => l.1 == 8)
  let cases ← arms.mapM arm
  let [(4, "if" :: test), (8, update), (4, ["return","result",";"])] := tail | none
  guard (test.getLast? == some "then")
  return ⟨selector, cases, ← predicate test.dropLast, ← assignment update⟩

structure Inputs where
  condition : BitVec 4
  n : Bool
  z : Bool
  c : Bool
  v : Bool

private def readValue (i : Inputs) : Value → Nat × Nat
  | .bits w n => (w,n)
  | .cond => (4,i.condition.toNat)
  | .slice hi lo => (hi+1-lo, i.condition.toNat / 2^lo % 2^(hi+1-lo))
  | .flag k => (1, (if k == "PSTATE.N" then i.n else if k == "PSTATE.Z" then i.z
                    else if k == "PSTATE.C" then i.c else i.v).toNat)

/-- Equality on like-sized bits, short-circuit Boolean conjunction, and a
possibly uninitialized local. The parser admits only the four flag names. -/
def evalPred (i : Inputs) (r : Option Bool) : Pred → Option Bool
  | .yes => some true
  | .var => r
  | .eq neg a b => do
    let (aw,av) := readValue i a
    let (bw,bv) := readValue i b
    guard (aw == bw)
    return (av == bv) != neg
  | .conj a b => do if ← evalPred i r a then evalPred i r b else return false
  | .neg p => (evalPred i r p).map (!·)

/-- A case without a matching clause or a read of an uninitialized local fails. -/
def execute (p : Procedure) (i : Inputs) : Option Bool := do
  let sel := readValue i p.selector
  let (_,_,rhs) ← p.cases.find? (fun (w,n,_) => (w,n) == sel)
  let x ← evalPred i none rhs
  if ← evalPred i (some x) p.guardExpr then evalPred i (some x) p.update else return x

/-- Relational semantics for the case-selection, conditional assignment and return. -/
inductive Runs (p : Procedure) (i : Inputs) : Bool → Prop
  | update {rhs x y}
      (select : p.cases.find? (fun (w,n,_) => (w,n) == readValue i p.selector) = some rhs)
      (assign : evalPred i none rhs.2.2 = some x)
      (guardTrue : evalPred i (some x) p.guardExpr = some true)
      (assignNext : evalPred i (some x) p.update = some y) : Runs p i y
  | keep {rhs x}
      (select : p.cases.find? (fun (w,n,_) => (w,n) == readValue i p.selector) = some rhs)
      (assign : evalPred i none rhs.2.2 = some x)
      (guardFalse : evalPred i (some x) p.guardExpr = some false) : Runs p i x

theorem execute_iff (p : Procedure) (i : Inputs) (y : Bool) : execute p i = some y ↔ Runs p i y := by
  constructor
  · intro h
    unfold execute at h
    dsimp only at h
    generalize hs : p.cases.find? (fun row => (row.1,row.2.1) == readValue i p.selector) = sel at h
    cases sel with
    | none => simp at h
    | some s =>
      rcases s with ⟨w,n,e⟩
      cases hx : evalPred i none e with
      | none => simp [hx] at h
      | some x =>
        cases hg : evalPred i (some x) p.guardExpr with
        | none => simp [hx,hg] at h
        | some b =>
          cases b with
          | false => have he : x = y := by simpa [hx,hg] using h
                     exact he ▸ Runs.keep hs hx hg
          | true => exact Runs.update hs hx hg (by simpa [hx,hg] using h)
  · intro h
    cases h with
    | update hs hx hg hy => simp [execute,hs,hx,hg,hy]
    | keep hs hx hg => simp [execute,hs,hx,hg]

/-- The admitted source language relative to the complete ingested helper body. -/
def SourceRuns (i : Inputs) (b : Bool) : Prop :=
  ∃ p, parse Source.conditionText = some p ∧ Runs p i b

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- An untrusted elaborator supplies a candidate AST. The next theorem checks it
against the full source once. All executions subsequently use that checked AST. -/
def procedure : Procedure := eval% ((parse Source.conditionText).getD default)

private theorem parses : parse Source.conditionText = some procedure := by decide +kernel

/-- Compare all 16 condition codes and all 16 NZCV combinations. -/
private theorem table :
    ∀ (cc : BitVec 4) (n z c v : Bool),
    execute procedure ⟨cc,n,z,c,v⟩ =
      some (Arm64.ConditionHolds (Arm64.CondCode.ofBits cc) ⟨n,z,c,v⟩) := by
  decide +kernel

theorem condition_agreement (i : Inputs) (b : Bool) :
    SourceRuns i b ↔ b = Arm64.ConditionHolds (Arm64.CondCode.ofBits i.condition)
      ⟨i.n,i.z,i.c,i.v⟩ := by
  rcases i with ⟨cc,n,z,c,v⟩
  simp only [SourceRuns, parses, Option.some.injEq, exists_eq_left', ← execute_iff,
    table, eq_comm (a := b)]

#print axioms condition_agreement

end BinaryLCM.ASL.Control

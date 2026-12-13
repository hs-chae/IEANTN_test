/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.ArithmeticSource

namespace BinaryLCM.ASL.Carry

structure Word where
  predWidth : Nat
  bits : BitVec (predWidth+1)

/-- Reading a word in an expression invokes the corresponding actual ASL function. -/
def Casts (m : Mode) (x : Word) (i : Int) : Prop := match m with
  | .unsigned => IntegerReader.Evaluates Inputs.uint .uint x.bits i
  | .signed => IntegerReader.Evaluates Inputs.sint .sint x.bits i

def castValue (m : Mode) (x : Word) : Int := match m with
  | .unsigned => x.bits.toNat | .signed => x.bits.toInt

theorem casts_iff (m : Mode) (x : Word) (i : Int) : Casts m x i ↔ i = castValue m x := by
  cases m with
  | unsigned => exact IntegerReader.official_uint x.bits i
  | signed => exact IntegerReader.official_sint x.bits i

def input (x y : BitVec (k+1)) (carry : Bool) : Arg → Word
  | .x => ⟨k,x⟩ | .y => ⟨k,y⟩ | .carry => ⟨0,BitVec.ofBool carry⟩

def localWord (args : Arg → Word) (r : BitVec (k+1)) : WordVar → Word
  | .input a => args a | .result => ⟨k,r⟩

def localSum (u s : Int) : SumVar → Int | .unsigned => u | .signed => s

def readValue (env : α → Word) (a : Read α) := castValue a.mode (env a.var)

def Sum.value (env : Arg → Word) (sum : Sum) : Int :=
  readValue env sum.left + readValue env sum.middle + readValue env sum.right

def Sum.Evaluates (env : Arg → Word) (sum : Sum) (v : Int) : Prop :=
  ∃ a b c : Int, Casts sum.left.mode (env sum.left.var) a ∧ Casts sum.middle.mode (env sum.middle.var) b ∧
    Casts sum.right.mode (env sum.right.var) c ∧ v = a + b + c

theorem sum_iff {env sum v} : Sum.Evaluates env sum v ↔ v = Sum.value env sum := by
  simp [Sum.Evaluates, casts_iff, Sum.value, readValue]

/-- Formal meaning of the signature-only two-argument primitive on a one-bit input:
append the bit once per repetition, starting with the length-zero vector. -/
def repeatBit (b : Bool) : (n : Nat) → BitVec n
  | 0 => 0#0
  | n+1 => repeatBit b n ++ BitVec.ofBool b

@[simp] theorem repeat_false (n : Nat) : repeatBit false n = 0#n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatBit, ih]

def Predicate.value (fill : Bool) (words : WordVar → Word) (sums : SumVar → Int) : Predicate → Bool
  | .zero v => (words v).bits == repeatBit fill ((words v).predWidth+1)
  | .equal r s => readValue words r == sums s

inductive Predicate.Evaluates (words : WordVar → Word) (sums : SumVar → Int) : Predicate → Bool → Prop
  | zero (source : parseZero Inputs.isZero Inputs.zeros Inputs.replicate = some fill) :
      Predicate.Evaluates words sums (.zero v) ((words v).bits == repeatBit fill ((words v).predWidth+1))
  | equal (read : Casts r.mode (words r.var) i) :
      Predicate.Evaluates words sums (.equal r s) (i == sums s)

theorem predicate_iff {words sums p b} : Predicate.Evaluates words sums p b ↔ b = Predicate.value false words sums p := by
  constructor
  · intro h; cases h with
    | zero src => cases Option.some.inj (src.symm.trans zero_source); rfl
    | equal h => rw [casts_iff] at h; cases h; rfl
  · rintro rfl; cases p with
    | zero v => exact .zero zero_source
    | equal r s => exact .equal ((casts_iff ..).mpr rfl)

def Choose.value (words : WordVar → Word) (sums : SumVar → Int) (choice : Choose) : Bool :=
  if choice.predicate.value false words sums then choice.yes else choice.no

def Choose.Evaluates (words : WordVar → Word) (sums : SumVar → Int) (choice : Choose) (v : Bool) : Prop :=
  ∃ b, choice.predicate.Evaluates words sums b ∧ v = (if b then choice.yes else choice.no)

theorem choose_iff {words sums choice b} : Choose.Evaluates words sums choice b ↔ b = Choose.value words sums choice := by
  simp [Choose.Evaluates, predicate_iff, Choose.value]

def pack (n z c v : Bool) : BitVec 4 := BitVec.ofBool n ++ BitVec.ofBool z ++ BitVec.ofBool c ++ BitVec.ofBool v

/-- Big-step meanings of the ordered declarations, integer slice, tests, and tuple return. -/
def Runs (p : Code) (x y : BitVec (k+1)) (carry : Bool) (out : BitVec (k+1) × BitVec 4) : Prop :=
  let args := input x y carry
  ∃ u s r z c v,
    p.unsigned.Evaluates args u ∧ p.signed.Evaluates args s ∧
    r = BitVec.ofInt (k+1) (localSum u s p.slice) ∧
    p.z.Evaluates (localWord args r) (localSum u s) z ∧
    p.c.Evaluates (localWord args r) (localSum u s) c ∧
    p.v.Evaluates (localWord args r) (localSum u s) v ∧
    out = (r, pack (r.getLsbD k) z c v)

def execute (p : Code) (x y : BitVec (k+1)) (carry : Bool) : BitVec (k+1) × BitVec 4 :=
  let args := input x y carry
  let sums := localSum (p.unsigned.value args) (p.signed.value args)
  let r := BitVec.ofInt (k+1) (sums p.slice)
  let words := localWord args r
  (r, pack (r.getLsbD k) (p.z.value words sums) (p.c.value words sums) (p.v.value words sums))

theorem execute_iff {p x y carry out} : @Runs k p x y carry out ↔ out = execute p x y carry := by
  simp [Runs, sum_iff, choose_iff, execute]

def Official (x y : BitVec (k+1)) (carry : Bool) (out : BitVec (k+1) × BitVec 4) : Prop :=
  ∃ p, parse Inputs.addWithCarry = some p ∧ Runs p x y carry out

def formula (x y : BitVec (k+1)) (carry : Bool) : BitVec (k+1) × BitVec 4 :=
  let u : Int := x.toNat + (y.toNat : Int) + carry.toNat
  let s : Int := x.toInt + y.toInt + carry.toNat
  let r := BitVec.ofInt (k+1) u
  (r, pack r.msb (r == 0) (decide ((r.toNat : Int) ≠ u)) (decide (r.toInt ≠ s)))

theorem official_iff (x y : BitVec (k+1)) (carry : Bool) (out) :
    Official x y carry out ↔ out = formula x y carry := by
  simp [Official, source, execute_iff, execute, code, Sum.value, readValue, castValue, input,
    localSum, localWord, Choose.value, Predicate.value, formula, BitVec.msb_eq_getLsbD_last]
  rfl

#print axioms official_iff
end BinaryLCM.ASL.Carry

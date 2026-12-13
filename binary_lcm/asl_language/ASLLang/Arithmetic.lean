import ASLLang.ArithmeticLegacy
import ASLLang.ArithmeticSlice
import ASL.CoreLanguage

set_option maxRecDepth 64000
set_option maxHeartbeats 2000000

namespace BinaryLCM.LanguageReference.Arithmetic
open BinaryLCM.ASL

private def inputWord (x y : BitVec (k+1)) (carry : Bool) : Carry.Arg → Carry.Word
  | .x => ⟨k,x⟩ | .y => ⟨k,y⟩ | .carry => ⟨0,BitVec.ofBool carry⟩

def read (r : Rules) (env : α → Carry.Word) (op : Carry.Read α) : Int :=
  wordCast r op.mode (env op.var)

def addThree (r : Rules) (env : Carry.Arg → Carry.Word) (code : Carry.Sum) : Int :=
  plus r (plus r (read r env code.left) (read r env code.middle)) (read r env code.right)

private theorem read_eq (env : α → Carry.Word) (op : Carry.Read α) :
    read actualRules env op = Carry.readValue env op :=
  (cast_compatibility op.mode (env op.var)).trans (oldCast_exact op.mode (env op.var))

theorem sum_refines (env : Carry.Arg → Carry.Word) (code : Carry.Sum) (v : Int) :
    code.Evaluates env v ↔ v = addThree actualRules env code := by
  rw [Carry.sum_iff]
  simp only [addThree,plus_exact,read_eq,Carry.Sum.value]

private def predicate (r : Rules) (ws : Carry.WordVar → Carry.Word) (sums : Carry.SumVar → Int) :
    Carry.Predicate → Bool
  | .zero w => r.equalBits.eval ((ws w).bits.toNat : Int) 0
  | .equal op sum => r.equalInt.eval (read r ws op) (sums sum)

def select (r : Rules) (b : Bool) (x y : α) : α :=
  if r.thenFirst then (if b then x else y) else (if b then y else x)

def chooseBit (r : Rules) (ws : Carry.WordVar → Carry.Word) (sums : Carry.SumVar → Int)
    (op : Carry.Choose) : Bool := select r (predicate r ws sums op.predicate) op.yes op.no

private theorem eq_int (a b : Int) : actualRules.equalInt.eval a b = (a == b) := by
  rw [actualRules_eq]
  rfl

theorem equalBits_zero (v : BitVec n) : actualRules.equalBits.eval (v.toNat : Int) 0 = (v == 0) := by
  rw [actualRules_eq]
  change ((v.toNat : Int) == 0) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Int.natCast_eq_zero]
  constructor
  · exact fun h => BitVec.eq_of_toNat_eq h
  · rintro rfl; rfl

private theorem pred_eq (ws : Carry.WordVar → Carry.Word) (sums : Carry.SumVar → Int)
    (p : Carry.Predicate) : predicate actualRules ws sums p = p.value false ws sums := by
  cases p with
  | zero w => simp [predicate,Carry.Predicate.value,equalBits_zero]
  | equal op sum => simp [predicate,Carry.Predicate.value,eq_int,read_eq]

theorem choose_refines (ws : Carry.WordVar → Carry.Word) (sums : Carry.SumVar → Int)
    (op : Carry.Choose) (b : Bool) : op.Evaluates ws sums b ↔ b = chooseBit actualRules ws sums op := by
  rw [Carry.choose_iff]
  unfold chooseBit
  rw [pred_eq, select, show actualRules.thenFirst = true from actualRules_eq ▸ rfl]
  rfl

/-- ACL2 LOGAPP uses the low operand's length. The reader decodes which operand's
    length and value occur in the original rule; a reversed rule changes this result. -/
def concat (r : Rules) (high : BitVec m) (low : BitVec n) : BitVec (m+n) :=
  if r.highFirst then high ++ low else (low ++ high).setWidth (m+n)

def pack (r : Rules) (n z c v : Bool) : BitVec 4 :=
  concat r (concat r (concat r (BitVec.ofBool n) (BitVec.ofBool z)) (BitVec.ofBool c)) (BitVec.ofBool v)

theorem packed_eq (n z c v : Bool) : pack actualRules n z c v = Carry.pack n z c v := by
  rw [actualRules_eq]
  rfl

private def localWord (args : Carry.Arg → Carry.Word) (res : BitVec (k+1)) : Carry.WordVar → Carry.Word
  | .input arg => args arg | .result => ⟨k,res⟩

private def localSum (u s : Int) : Carry.SumVar → Int | .unsigned => u | .signed => s

/-- Typed legacy-to-model interpretation of any program accepted by the 2019
    AddWithCarry grammar. All intermediate values are computed from operands.
    This reference calculation has no dependency on a DeepMind instruction. -/
def run (rules : Rules) (p : Carry.Code) (x y : BitVec (k+1)) (ci : Bool) : BitVec (k+1) × BitVec 4 :=
  let inputs := inputWord x y ci
  let sums := localSum (addThree rules inputs p.unsigned) (addThree rules inputs p.signed)
  let output := lowSlice (sums p.slice) (k+1)
  let vars := localWord inputs output
  (output, pack rules (output.getLsbD k) (chooseBit rules vars sums p.z)
    (chooseBit rules vars sums p.c) (chooseBit rules vars sums p.v))

/-- This is extensional for the entire accepted, typed legacy syntax, including programs
    that select a different input register, signedness, test value, or sum to slice. -/
theorem interpreter_refines_reference (p : Carry.Code) (x y : BitVec (k+1)) (ci : Bool) (out) :
    Carry.Runs p x y ci out ↔ out = run actualRules p x y ci := by
  unfold Carry.Runs run
  simp only [sum_refines,choose_refines,lowSlice_eq,packed_eq]
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

/-- Actual complete legacy XML source supplies the selected typed program. -/
def program := (Carry.parse Inputs.addWithCarry).get (Carry.source ▸ rfl)
theorem program_selected : Carry.parse Inputs.addWithCarry = some program := (Option.some_get _).symm

def addWithCarry (x y : BitVec (k+1)) (c : Bool) : BitVec (k+1) × BitVec 4 :=
  run actualRules program x y c

theorem source_exact (x y : BitVec (k+1)) (c : Bool) (v) :
    Carry.Official x y c v ↔ v = addWithCarry x y c := by
  simp only [Carry.Official,program_selected,Option.some.injEq,exists_eq_left']
  exact interpreter_refines_reference ..

theorem addWithCarry_eq (x y : BitVec 64) (c : Bool) :
    addWithCarry x y c = CoreLanguage.sumCall x y c :=
  ((source_exact x y c _).mp (Classical.choose_spec _)).symm

#print axioms interpreter_refines_reference
#print axioms addWithCarry_eq
end BinaryLCM.LanguageReference.Arithmetic

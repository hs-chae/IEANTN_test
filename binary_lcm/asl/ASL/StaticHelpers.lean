/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.ArithmeticMeaning
import ASL.DecodeLocals

/-! Source semantics of the helper calls used by the static Decode/Postdecode interpreter.
The equality of partial functions also compares rejection on ill-formed raw bit values. -/
namespace BinaryLCM.ASL.StaticHelpers
open Lexer

private def arms (width : Nat) : List Line → Option (List (Nat × String)) := List.mapM fun l => do
  let (8,["when", pat, "return", label, ";"]) := l | none
  let (w,n) ← literal pat
  guard (w == width)
  return (n,label)

private def enumTable (source name ty digit : String) (width : Nat) : Option (List (Nat × String)) := do
  let (0, header) :: (4,["case","op","of"]) :: rest := lines source | none
  guard (header == [ty,name,"(","bits","(",digit,")","op",")"])
  arms width rest

private def shifts := enumTable Inputs.decodeShift "DecodeShift" "ShiftType" "2" 2
private def extensionTable := enumTable Inputs.decodeRegExtend "DecodeRegExtend" "ExtendType" "3" 3

inductive Fill | zero | sign deriving DecidableEq

private def extendBody (raw name : String) : Option Fill := do
  let [(0,head), (4,pre), (4,ret), (0,head2), (4,ret2)] := lines raw | none
  guard (head == ["bits","(","N",")",name,"(","bits","(","M",")","x",",","integer","N",")"])
  guard (pre == ["assert","N",">","=","M",";"])
  guard (head2 == ["bits","(","N",")",name,"(","bits","(","M",")","x",")"])
  guard (ret2 == ["return",name,"(","x",",","N",")",";"])
  match ret with
  | ["return","Zeros","(","N","-","M",")",":","x",";"] => some .zero
  | ["return","Replicate","(","x","<","M","-","1",">",",","N","-","M",")",":","x",";"] => some .sign
  | _ => none

set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

private theorem shifts_checked : shifts = some [(0,"ShiftType_LSL"),(1,"ShiftType_LSR"),
    (2,"ShiftType_ASR"),(3,"ShiftType_ROR")] := by decide +kernel
private theorem extends_checked : extensionTable = some [(0,"ExtendType_UXTB"),(1,"ExtendType_UXTH"),
    (2,"ExtendType_UXTW"),(3,"ExtendType_UXTX"),(4,"ExtendType_SXTB"),(5,"ExtendType_SXTH"),
    (6,"ExtendType_SXTW"),(7,"ExtendType_SXTX")] := by decide +kernel
private theorem zero_checked : extendBody Inputs.zeroExtend "ZeroExtend" = some .zero := by decide +kernel
private theorem sign_checked : extendBody Inputs.signExtend "SignExtend" = some .sign := by decide +kernel

private theorem bit_repeat (b : Bool) (n i : Nat) : (Carry.repeatBit b n).getLsbD i = (decide (i < n) && b) := by
  induction n generalizing i with
  | zero => simp [Carry.repeatBit]
  | succ n ih =>
    rw [Carry.repeatBit, BitVec.getLsbD_append, BitVec.getLsbD_ofBool, ih]
    cases i <;> simp

/-- The high extension bits are produced by bit replication; the original low bits are
retained in their original order by the ASL concatenation operator. -/
private def extendValue (x : BitVec n) (k : Nat) (b : Bool) : BitVec k :=
  (Carry.repeatBit b (k-n) ++ x).setWidth k

private theorem zero_value {n k : Nat} (x : BitVec n) (_h : n ≤ k) :
    extendValue x k false = x.setWidth k := by
  ext i hi
  simp [extendValue, BitVec.getElem_setWidth, BitVec.getLsbD_append]
  by_cases hr : i < n
  · simp [hr]
  · simp [hr, BitVec.getLsbD_of_ge x i (by omega : n ≤ i)]

private theorem sign_value {n k : Nat} (x : BitVec n) (h : n ≤ k) :
    extendValue x k x.msb = x.signExtend k := by
  ext i hi
  simp only [extendValue, BitVec.getElem_setWidth, BitVec.getLsbD_append, bit_repeat, BitVec.getElem_signExtend]
  by_cases hr : i < n
  · simp [hr]
  · simp [hr, show i - n < k - n by omega]

private def zeroBit : Option Bool := Carry.parseZero Inputs.isZero Inputs.zeros Inputs.replicate

private def extend (op : Option Fill) (n x k : Nat) : Option Local.Value := do
  let f ← op
  guard (x < 2^n && n ≤ k)
  let w := BitVec.ofNat n x
  let b : Bool ← match f with
    | .zero => zeroBit
    | .sign => if 0 < n then some (w.getLsbD (n-1)) else none
  return .bits k (extendValue w k b).toNat

private def enumResult (table : Option (List (Nat × String))) (x : Nat) : Option Local.Value := do
  let t ← table
  return .enum (← t.lookup x)

private def readUInt (n x : Nat) : Option Local.Value := do
  let k+1 := n | none
  guard (x < 2^(k+1))
  let p ← IntegerReader.parse Inputs.uint .uint
  let i ← IntegerReader.runBlock (BitVec.ofNat (k+1) x) 0 p.body
  return .num i.toNat

/-- Independent replacements for the six functions supplied to Decode's expression
semantics. Each selection is checked against the complete official helper text. -/
def sourceCall : String → List Local.Value → Option Local.Value
  | "UInt", [.bits n x] => readUInt n x
  | "Zeros", [.num n] => return .bits n (Carry.repeatBit (← zeroBit) n).toNat
  | "ZeroExtend", [.bits n x,.num k] => extend (extendBody Inputs.zeroExtend "ZeroExtend") n x k
  | "SignExtend", [.bits n x,.num k] => extend (extendBody Inputs.signExtend "SignExtend") n x k
  | "DecodeShift", [.bits 2 x] => enumResult shifts x
  | "DecodeRegExtend", [.bits 3 x] => enumResult extensionTable x
  | _,_ => none

private theorem uint_eq (n x : Nat) : readUInt n x = Local.call "UInt" [.bits n x] := by
  cases n with
  | zero => simp [readUInt, Local.call, guard, failure]
  | succ k =>
    by_cases h : x < 2^(k+1)
    · simp [readUInt, Local.call, guard, h, IntegerReader.uint_source.1, IntegerReader.uint_run,
        IntegerReader.Width, -Int.natCast_emod, Nat.mod_eq_of_lt h]
    · simp [readUInt, Local.call, guard, h, failure]

private theorem zero_eq (n x k : Nat) :
    extend (extendBody Inputs.zeroExtend "ZeroExtend") n x k = Local.call "ZeroExtend" [.bits n x, .num k] := by
  by_cases h : n ≤ k
  · by_cases hx : x < 2^n
    · have hy : x < 2^k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
      simp [extend, zero_checked, zeroBit, Carry.zero_source, Local.call, guard, h, hx, zero_value _ h,
        Nat.mod_eq_of_lt hy]
    · simp [extend, zero_checked, Local.call, guard, h, hx, failure]
  · simp [extend, zero_checked, Local.call, guard, h, failure]

private theorem sign_eq (n x k : Nat) :
    extend (extendBody Inputs.signExtend "SignExtend") n x k = Local.call "SignExtend" [.bits n x, .num k] := by
  by_cases h : n ≤ k
  · by_cases hx : x < 2^n <;> by_cases hn : 0 < n <;>
      simp [extend, sign_checked, Local.call, guard, h, hx, hn, ← BitVec.msb_eq_getLsbD_last, sign_value _ h, failure]
  · simp [extend, sign_checked, Local.call, guard, h, failure]

private theorem shift_eq (x : Nat) : enumResult shifts x = Local.call "DecodeShift" [.bits 2 x] := by
  rw [shifts_checked]
  match x with | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem regExtend_eq (x : Nat) : enumResult extensionTable x = Local.call "DecodeRegExtend" [.bits 3 x] := by
  rw [extends_checked]
  match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem call_eq (f : String) (vs : List Local.Value) : sourceCall f vs = Local.call f vs := by
  unfold sourceCall
  split
  · exact uint_eq ..
  · simp [zeroBit, Carry.zero_source, Local.call]
  · exact zero_eq ..
  · exact sign_eq ..
  · exact shift_eq ..
  · exact regExtend_eq ..
  · unfold Local.call; split <;> simp_all

#print axioms call_eq
end BinaryLCM.ASL.StaticHelpers

namespace BinaryLCM.ASL.SourceLocals

/-- Unbounded static ASL evaluation invoking the six parsed library definitions. -/
def Terminates := Local.TerminatesWith StaticHelpers.sourceCall

theorem terminates_iff {cfg : Local.Config} {env : Local.Env} :
    Terminates cfg env ↔ Local.Terminates cfg env :=
  Local.terminatesWith_iff StaticHelpers.sourceCall StaticHelpers.call_eq

#print axioms terminates_iff
end BinaryLCM.ASL.SourceLocals

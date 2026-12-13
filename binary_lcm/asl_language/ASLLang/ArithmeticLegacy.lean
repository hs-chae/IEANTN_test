import ASLLang.ArithmeticRules
import ASLLang.ArithmeticDispatch
import ASL.ArithmeticMeaning

set_option maxRecDepth 64000
set_option maxHeartbeats 2000000

namespace BinaryLCM.LanguageReference.Arithmetic
open BinaryLCM.ASL

structure LegacyRules where
  add : ZOp
  sub : ZOp
  eq : Bool
  uint : Cast
  sint : Cast
  shiftsOne : Bool
  deriving BEq, DecidableEq

private def oldArith (raw name : String) : Option ZOp := do
  let ["let",n,"(x:","bigint)","(y:","bigint):","bigint","=",fn,"x","y"] := SExpr.tokens raw | none
  guard (n == name)
  match fn with | "Z.add" => pure .add | "Z.sub" => pure .sub | "Z.mul" => pure .mul | _ => none

private def oldEq (raw : String) : Option Bool := do
  let ["let","prim_eq_int","(x:","bigint)","(y:","bigint):","bool","=",fn,"x","y"] := SExpr.tokens raw | none
  match fn with | "Z.equal" => pure true | _ => none

private def oldCast (raw name : String) : Option Cast := do
  let ["let",n,"(x:","bitvector):","bigint","=",fn,"x.v","0","x.n"] := SExpr.tokens raw | none
  guard (n == name)
  match fn with | "Z.extract" => pure .unsigned | "Z.signed_extract" => pure .signed | _ => none

/-- ASLi's OTT grammar, operator overload, positive-base specialization and Zarith
    primitive. The full old conditional is consumed; the else block is unreachable
    precisely when the reader raises the fixed base two. -/
private def baseTwoPower : Option Bool := do
  guard (SExpr.tokens Input.powerGrammar == ["|","^","::","::","Power"])
  guard (SExpr.tokens Input.powerBinding == ["__operator2","^","=","pow_int_int,","pow_real_int;"])
  let [(0,h),(4,test),(8,taken),(4,el),(8,check),(8,init),(8,loop),(12,step),(8,ret)] :=
    Lexer.lines Input.powerCode | none
  guard (h == ["integer","pow_int_int","(","integer","x",",","integer","y",")"])
  guard (test == ["if","x","=","=","2","then"] && taken == ["return","pow2_int","(","y",")",";"])
  guard (el == ["else"] && check == ["assert","y",">","=","0",";"] &&
    init == ["integer","result","=","1",";"] && loop == ["for","i","=","1","to","y"] &&
    step == ["result","=","result","*","x",";"] && ret == ["return","result",";"])
  let ["let","prim_pow2_int","(x:","bigint):","bigint","=",shift,"Z.one","(Z.to_int","x)"] :=
    SExpr.tokens Input.powerTwo | none
  match shift with | "Z.shift_left" => pure true | "Z.shift_right" => pure false | _ => none

def legacyRules : Option LegacyRules := do
  return ⟨← oldArith Input.prim_add_int "prim_add_int", ← oldArith Input.prim_sub_int "prim_sub_int",
    ← oldEq Input.prim_eq_int, ← oldCast Input.prim_cvt_bits_uint "prim_cvt_bits_uint",
    ← oldCast Input.prim_cvt_bits_sint "prim_cvt_bits_sint", ← baseTwoPower⟩

def oldExpected : LegacyRules := ⟨.add,.sub,true,.unsigned,.signed,true⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem legacy_checked : legacyRules = some oldExpected := by decide +kernel

def legacy := legacyRules.get (legacy_checked ▸ rfl)
theorem legacy_eq : legacy = oldExpected := Option.some.inj ((Option.some_get _).trans legacy_checked)

attribute [irreducible] legacy

def shiftedOne (left : Bool) (n : Nat) : Nat := if left then 1 <<< n else 1 >>> n
theorem power_compatibility (n : Nat) : shiftedOne legacy.shiftsOne n = 2^n := by
  simp [shiftedOne,legacy_eq,oldExpected,Nat.shiftLeft_eq]

theorem executable_power_agrees (n : Nat) :
    executablePower.eval 2 n = shiftedOne legacy.shiftsOne n := by
  rw [executablePower_eq, power_compatibility]
  rfl

/-- Signed interpretation of the low positive-width two's-complement field. -/
def cast (ty : Cast) (b : BitVec (k+1)) : Int :=
  match ty with
  | .unsigned => b.toNat
  | .signed => if b.getLsbD k then (b.toNat : Int) - 2^(k+1) else b.toNat

def wordCast (r : Rules) (m : Carry.Mode) (w : Carry.Word) : Int :=
  cast (match m with | .unsigned => r.uint | .signed => r.sint) w.bits

def oldWordCast (m : Carry.Mode) (w : Carry.Word) : Int :=
  let n := w.predWidth+1
  match (match m with | .unsigned => legacy.uint | .signed => legacy.sint) with
  | .unsigned => w.bits.toNat
  | .signed => if w.bits.getLsbD w.predWidth then
      (w.bits.toNat : Int) - executablePower.eval 2 n else w.bits.toNat

theorem oldCast_exact (m : Carry.Mode) (w : Carry.Word) :
    oldWordCast m w = Carry.castValue m w := by
  cases w with
  | mk k bits =>
    cases m with
    | unsigned => simp [oldWordCast,legacy_eq,oldExpected,Carry.castValue]
    | signed =>
      simp only [oldWordCast, executable_power_agrees, power_compatibility, Carry.castValue]
      rw [legacy_eq]
      simp [oldExpected, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]

theorem cast_compatibility (m : Carry.Mode) (w : Carry.Word) :
    wordCast actualRules m w = oldWordCast m w := by
  cases m <;> simp [oldWordCast,wordCast,cast,actualRules_eq,expected,executable_power_agrees,legacy_eq,
    oldExpected,shiftedOne,Nat.shiftLeft_eq]

/-- The ACL2 primitive accepts a zero-width UInt. Its SInt primitive uses pos-fix;
    callers of the historical signed reader have positive width. -/
def readUInt {n : Nat} (x : BitVec n) : Int :=
  match actualRules.uint with
  | .unsigned => x.toNat
  | .signed => x.toInt

def readSInt (x : BitVec (k+1)) : Int := wordCast actualRules .signed ⟨k,x⟩

theorem readUInt_eq {n : Nat} (x : BitVec n) : readUInt x = (x.toNat : Int) := by
  cases n with
  | zero => simp [readUInt,actualRules_eq,expected]
  | succ k =>
    calc
      readUInt x = wordCast actualRules .unsigned ⟨k,x⟩ := by
        unfold readUInt
        rw [actualRules_eq]
        rfl
      _ = oldWordCast .unsigned ⟨k,x⟩ := cast_compatibility ..
      _ = (x.toNat : Int) := oldCast_exact .unsigned ⟨k,x⟩

theorem readSInt_eq (x : BitVec (k+1)) : readSInt x = x.toInt :=
  (cast_compatibility .signed ⟨k,x⟩).trans (oldCast_exact .signed ⟨k,x⟩)

theorem official_uint_iff (x : BitVec (k+1)) (v : Int) :
    IntegerReader.Evaluates Inputs.uint .uint x v ↔ v = readUInt x := by
  rw [readUInt_eq]
  exact IntegerReader.official_uint x v

theorem official_sint_iff (x : BitVec (k+1)) (v : Int) :
    IntegerReader.Evaluates Inputs.sint .sint x v ↔ v = readSInt x := by
  rw [readSInt_eq]
  exact IntegerReader.official_sint x v

def plus (r : Rules) (a b : Int) : Int :=
  if r.binLeft then r.plus.eval a b else r.plus.eval b a

def legacyAdd (a b : Int) := (ArithLaw.mk legacy.add .lhs .rhs).eval a b

theorem add_compatibility (a b : Int) : plus actualRules a b = legacyAdd a b := by
  rw [actualRules_eq,legacyAdd,legacy_eq]
  rfl

theorem plus_exact (a b : Int) : plus actualRules a b = a+b := by
  rw [add_compatibility,legacyAdd,legacy_eq]
  rfl

end BinaryLCM.LanguageReference.Arithmetic

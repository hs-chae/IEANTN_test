import SemanticFP.Procedure
import SemanticFP.Reference

namespace SemanticFP.UnpackSource
open Procedure SemanticFPInput

inductive Kind | zero | nonzero | infinity | qnan | snan deriving DecidableEq, Repr
def kind : String → Reader Kind
  | "FPType_Zero" => pure .zero | "FPType_Nonzero" => pure .nonzero
  | "FPType_Infinity" => pure .infinity | "FPType_QNaN" => pure .qnan
  | "FPType_SNaN" => pure .snan | _ => failure

structure Window where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

def Window.read (w : Window) (n : Nat) : Nat := n / 2^w.low % 2^(w.high+1-w.low)

structure Program where
  ahp : Bool
  signBit : Nat
  exponent : Window
  fraction : Window
  flushOn : Bool
  zeroType : Kind
  subType : Kind
  infType : Kind
  nanOneType : Kind
  nanElseType : Kind
  normalType : Kind
  subExponent : Nat
  subFractionShift : Nat
  infinityExponent : Nat
  nanBit : Nat
  nanWhen : Bool
  signWhen : Bool
  bias : Nat
  fractionShift : Nat
  deriving DecidableEq, Repr

private def procHeader (name : String) := (tokens! "( FPType , bit , real )") ++ [name] ++ (tokens! "( bits ( N ) fpval , FPCRType fpcr )")

def wrapper : Reader Bool := do
  expect 0 (procHeader "FPUnpack")
  let clear ← bit (← one 4 (tokens! "fpcr . AHP = ? ;"))
  expect 4 (tokens! "( fp_type , sign , value ) = FPUnpackBase ( fpval , fpcr ) ;")
  expect 4 (tokens! "return ( fp_type , sign , value ) ;")
  return clear

private def window (name : String) : Reader Window := do
  let [hi,lo] ← takeRow 8 ([name] ++ (tokens! "= fpval < ? : ? > ;")) | failure
  return ⟨← nat hi, ← nat lo⟩

/-- The earlier format bodies are skipped only after their actual guards have been
checked false at N=64. All tokens in the selected body, return and wrapper are consumed. -/
def body (ahp : Bool) : Reader Program := do
  expect 0 (procHeader "FPUnpackBase")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  for keyword in ["if","elsif"] do
    let width ← nat (← one 4 ([keyword] ++ (tokens! "N == ? then")))
    liftValue (ensure (64 != width))
    skipUntaken 4
  expect 4 (tokens! "else")
  let signBit ← nat (← one 8 (tokens! "sign = fpval < ? > ;"))
  let exp ← window "exp64"
  let frac ← window "frac64"
  expect 8 (tokens! "if IsZero ( exp64 ) then")
  let fz ← bit (← one 12 (tokens! "if IsZero ( frac64 ) || fpcr . FZ == ? then"))
  let zeroType ← kind (← one 16 (tokens! "fptype = ? ; value = 0.0 ;"))
  expect 16 (tokens! "if ! IsZero ( frac64 ) then")
  expect 20 (tokens! "FPProcessException ( FPExc_InputDenorm , fpcr ) ;")
  expect 12 (tokens! "else")
  let [sub,subExp,subShift] ← takeRow 16
    (tokens! "fptype = ? ; value = 2.0 ^ - ? * ( Real ( UInt ( frac64 ) ) * 2.0 ^ - ? ) ;") | failure
  expect 8 (tokens! "elsif IsOnes ( exp64 ) then")
  expect 12 (tokens! "if IsZero ( frac64 ) then")
  let [inf,infExp] ← takeRow 16 (tokens! "fptype = ? ; value = 2.0 ^ ? ;") | failure
  expect 12 (tokens! "else")
  let [nanBit,nanWhen,nan1,nanElse] ← takeRow 16
    (tokens! "fptype = if frac64 < ? > == ? then ? else ? ;") | failure
  expect 16 (tokens! "value = 0.0 ;")
  expect 8 (tokens! "else")
  let normal ← kind (← one 12 (tokens! "fptype = ? ;"))
  let [bias,shift] ← takeRow 12
    (tokens! "value = 2.0 ^ ( UInt ( exp64 ) - ? ) * ( 1.0 + Real ( UInt ( frac64 ) ) * 2.0 ^ - ? ) ;") | failure
  let sign ← bit (← one 4 (tokens! "if sign == ? then value = - value ;"))
  expect 4 (tokens! "return ( fptype , sign , value ) ;")
  return ⟨ahp,signBit,exp,frac,fz,zeroType,← kind sub,← kind inf,← kind nan1,← kind nanElse,
    normal,← nat subExp,← nat subShift,← nat infExp,← nat nanBit,← bit nanWhen,sign,← nat bias,← nat shift⟩

def parse (wrapperRows baseRows : List Row) : Option Program := do
  let clear ← readAll wrapper wrapperRows
  readAll (body clear) baseRows

def binary64Program : Program :=
  ⟨false,63,⟨62,52⟩,⟨51,0⟩,true,.zero,.nonzero,.infinity,.qnan,.snan,.nonzero,
    1022,52,1000000,51,true,true,1023,52⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option cbv.maxSteps 6000000
theorem source_parses : parse rowsFPUnpack rowsFPUnpackBase = some binary64Program := by cbv

def program := (parse rowsFPUnpack rowsFPUnpackBase).get (by rw [source_parses]; rfl)
theorem program_eq : program = binary64Program := by simp [program,source_parses]

structure Outcome where
  cls : Kind
  sign : Bool
  value : ℚ
  exponentField : Nat
  fractionField : Nat
  inputDenorm : Bool
  deriving DecidableEq

/-- The returned numeric component is signed even for the real infinity sentinel.
InputDenorm is the event sent to FPProcessException while unpacking. -/
def execute (p : Program) (w : UInt64) (flush : Bool) : Outcome :=
  let u := w.toNat
  let sign := u.testBit p.signBit
  let e := p.exponent.read u
  let f := p.fraction.read u
  let ones := 2^(p.exponent.high+1-p.exponent.low)-1
  let result : Kind × ℚ × Bool :=
    if e=0 then
      if f=0 ∨ flush=p.flushOn then (p.zeroType,0,decide (f≠0))
      else (p.subType,Arm.pow2 (-(p.subExponent:ℤ))*((f:ℚ)*Arm.pow2 (-(p.subFractionShift:ℤ))),false)
    else if e=ones then
      if f=0 then (p.infType,Arm.pow2 (p.infinityExponent:ℤ),false)
      else (if f.testBit p.nanBit=p.nanWhen then p.nanOneType else p.nanElseType,0,false)
    else (p.normalType,Arm.pow2 ((e:ℤ)-p.bias)*(1+(f:ℚ)*Arm.pow2 (-(p.fractionShift:ℤ))),false)
  ⟨result.1,sign,if sign=p.signWhen then -result.2.1 else result.2.1,e,f,result.2.2⟩

/-- The AHP wrapper writes only the half-precision control. The selected binary64
base program reads FZ, so its raw value passes through the wrapper. -/
structure Control where
  ahp : Bool
  fz : Bool

def callWrapper (w : UInt64) (actual : Control) : Outcome :=
  let call := { actual with ahp := program.ahp }
  execute program w call.fz

def unpack (w : UInt64) (flush : Bool) : Outcome := callWrapper w ⟨false,flush⟩

theorem wrapper_ignores_initial_ahp (w : UInt64) (actual : Control) :
    callWrapper w actual = unpack w actual.fz := rfl

/-- The fixed arithmetic fragment accepts signed zero and nonzero normals. -/
def project (r : Outcome) : Option Arm.Value :=
  if r.cls=.zero then some ⟨r.sign,0⟩
  else if r.cls=.nonzero ∧ r.exponentField≠0 then some ⟨r.sign,|r.value|⟩
  else none

end SemanticFP.UnpackSource

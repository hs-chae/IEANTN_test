import SemanticFP.SpecialSource
import SemanticFP.Operand

namespace SemanticFP.NaNSource
open Procedure SemanticFPInput UnpackSource

inductive Side | left | right deriving DecidableEq, Repr
private def side : String → Reader Side
  | "type1" => pure .left | "type2" => pure .right | _ => failure
private def opName : Side → String | .left => "op1" | .right => "op2"
private def typeName (k : Side) : String := if k=.left then "type1" else "type2"

def selectParser : Reader (List (Side × Kind)) := do
  expect 0 (tokens! "( boolean , bits ( N ) ) FPProcessNaNs ( FPType type1 , FPType type2 ,")
  expect 33 (tokens! "bits ( N ) op1 , bits ( N ) op2 ,")
  expect 33 (tokens! "FPCRType fpcr )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  let alternatives ← ["if","elsif","elsif","elsif"].mapM fun join => do
    let [which,cls] ← takeRow 4 ([join] ++ (tokens! "? == ? then")) | failure
    let k ← side which
    let t ← UnpackSource.kind cls
    expect 8 ((tokens! "done = TRUE ; result = FPProcessNaN (") ++ [typeName k,",",opName k] ++
      (tokens! ", fpcr ) ;"))
    return (k,t)
  expect 4 (tokens! "else")
  expect 8 (tokens! "done = FALSE ; result = Zeros ( ) ;")
  expect 4 (tokens! "return ( done , result ) ;")
  return alternatives

structure Quiet where
  top : Nat
  signalType : Kind
  setBit : Bool
  useDefault : Bool
  deriving DecidableEq, Repr

def quietParser : Reader Quiet := do
  expect 0 (tokens! "bits ( N ) FPProcessNaN ( FPType fptype , bits ( N ) op , FPCRType fpcr )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  expect 4 (tokens! "assert fptype IN { FPType_QNaN , FPType_SNaN } ;")
  expect 4 (tokens! "case N of")
  expect 8 (tokens! "when 16 topfrac = 9 ;")
  expect 8 (tokens! "when 32 topfrac = 22 ;")
  let top ← nat (← one 8 (tokens! "when 64 topfrac = ? ;"))
  expect 4 (tokens! "result = op ;")
  let sig ← UnpackSource.kind (← one 4 (tokens! "if fptype == ? then"))
  let set ← bit (← one 8 (tokens! "result < topfrac > = ? ;"))
  expect 8 (tokens! "FPProcessException ( FPExc_InvalidOp , fpcr ) ;")
  let dn ← bit (← one 4 (tokens! "if fpcr . DN == ? then"))
  expect 8 (tokens! "result = FPDefaultNaN ( ) ;")
  expect 4 (tokens! "return result ;")
  return ⟨top,sig,set,dn⟩

def order : List (Side × Kind) := [(.left,.snan),(.right,.snan),(.left,.qnan),(.right,.qnan)]
set_option maxRecDepth 65536
set_option cbv.maxSteps 3000000
theorem priorities : readAll selectParser rowsFPProcessNaNs = some order := by cbv
theorem quiet_parses : readAll quietParser rowsFPProcessNaN = some ⟨51,.snan,true,true⟩ := by cbv

def chosen (a b : Kind) : Option Side :=
  let rows := (readAll selectParser rowsFPProcessNaNs).get (by rw [priorities]; rfl)
  (rows.find? fun p => (if p.1=.left then a else b) = p.2).map Prod.fst

theorem chosen_eq (a b : Kind) : chosen a b =
    if a=.snan then some .left else if b=.snan then some .right
    else if a=.qnan then some .left else if b=.qnan then some .right else none := by
  simp only [chosen,priorities,Option.get_some,order]
  cases a <;> cases b <;> rfl

def quiet (bits : UInt64) (cls : Kind) (defaultNaN : Bool) : UInt64 × Bool :=
  let p := (readAll quietParser rowsFPProcessNaN).get (by rw [quiet_parses]; rfl)
  let exc := cls = p.signalType
  let result := if exc then (StatusSource.assign bits.toNat p.top p.setBit).toUInt64 else bits
  (if defaultNaN=p.useDefault then SpecialSource.encode .defaultNaN false else result,decide exc)

theorem quiet_eq (bits : UInt64) (cls : Kind) (dn : Bool) : quiet bits cls dn =
    (if dn then (0x7ff8000000000000 : UInt64) else
     if cls=.snan then (bits.toNat ||| (1 <<< 51)).toUInt64 else bits,decide (cls=.snan)) := by
  simp [quiet,quiet_parses,StatusSource.assign,SpecialSource.encode_eq]

def process (x y : UInt64) (a b : Kind) (fpcr : UInt32) (fpsr : Nat) :
    Option (UInt64 × StatusSource.Result) := do
  let s ← chosen a b
  let (bits,invalid) := if s=.left then quiet x a (RegisterSource.controls fpcr).defaultNaN
    else quiet y b (RegisterSource.controls fpcr).defaultNaN
  return (bits,if invalid then StatusSource.process .invalid fpcr.toNat fpsr 0 false else .a64 fpsr)

theorem absent_on_finite (a b : Kind) (ha : a=.zero ∨ a=.nonzero) (hb : b=.zero ∨ b=.nonzero) :
    chosen a b = none := by
  rw [chosen_eq]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rfl

theorem process_none_of_admitted (x y : UInt64) {a b : Arm.Value}
    (hx : Arm.unpack64 x = some a) (hy : Arm.unpack64 y = some b) :
    process x y (unpack x false).cls (unpack y false).cls 0 0 = none := by
  simp [process,absent_on_finite _ _ (accepted_value hx).1 (accepted_value hy).1]

end SemanticFP.NaNSource

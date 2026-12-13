import SemanticFP.Operand

namespace SemanticFP.CompareSource
open Procedure SemanticFPInput UnpackSource

structure Rule where
  unordered : Nat
  equal : Nat
  less : Nat
  greater : Nat
  deriving DecidableEq, Repr

private def nzcv (indent : Nat) : Reader Nat := do
  let s ← one indent (tokens! "result = ? ;")
  let ['\'',n,z,c,v,'\''] := s.toList | failure
  let mut result := 0
  for b in [n,z,c,v] do
    if b = '0' then result := 2*result
    else if b = '1' then result := 2*result+1
    else failure
  return result

def parser : Reader Rule := do
  expect 0 (tokens! "bits ( 4 ) FPCompare ( bits ( N ) op1 , bits ( N ) op2 , boolean signal_nans , FPCRType fpcr )")
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  expect 4 (tokens! "( type1 , sign1 , value1 ) = FPUnpack ( op1 , fpcr ) ;")
  expect 4 (tokens! "( type2 , sign2 , value2 ) = FPUnpack ( op2 , fpcr ) ;")
  expect 4 (tokens! "if type1 == FPType_SNaN || type1 == FPType_QNaN || type2 == FPType_SNaN || type2 == FPType_QNaN then")
  let nan ← nzcv 8
  expect 8 (tokens! "if type1 == FPType_SNaN || type2 == FPType_SNaN || signal_nans then")
  expect 12 (tokens! "FPProcessException ( FPExc_InvalidOp , fpcr ) ;")
  expect 4 (tokens! "else")
  expect 8 (tokens! "if value1 == value2 then")
  let eq ← nzcv 12
  expect 8 (tokens! "elsif value1 < value2 then")
  let lt ← nzcv 12
  expect 8 (tokens! "else")
  let gt ← nzcv 12
  expect 4 (tokens! "return result ;")
  return ⟨nan,eq,lt,gt⟩

def expected : Rule := ⟨3,6,8,2⟩
set_option maxRecDepth 65536
set_option cbv.maxSteps 2000000
theorem source_parses : readAll parser rowsFPCompare = some expected := by cbv
def rule := (readAll parser rowsFPCompare).get (by rw [source_parses]; rfl)
theorem rule_eq : rule = expected := by simp [rule,source_parses]

def ordered (a b : ℚ) : Nat := if a=b then rule.equal else if a<b then rule.less else rule.greater

def isNaN (c : Kind) := c=.snan || c=.qnan

def full (a b : Outcome) (signal : Bool) : Nat × Bool :=
  if isNaN a.cls || isNaN b.cls then
    (rule.unordered,a.cls=.snan || b.cls=.snan || signal)
  else (ordered a.value b.value,false)

theorem full_eq (a b : Outcome) (signal : Bool) : full a b signal =
    if isNaN a.cls || isNaN b.cls then (3,a.cls=.snan || b.cls=.snan || signal)
    else (if a.value=b.value then 6 else if a.value<b.value then 8 else 2,false) := by
  simp only [full,ordered,rule_eq,expected]

def fixed (x y : UInt64) : Option Nat := do
  let _ ← operand x
  let _ ← operand y
  let (flags,invalid) := full (unpack x false) (unpack y false) true
  if invalid then none else return flags

theorem fixed_eq (x y : UInt64) : fixed x y = Arm.compare64 x y := by
  unfold fixed Arm.compare64
  rw [operand_eq,operand_eq]
  cases hx : Arm.unpack64 x with
  | none => rfl
  | some a =>
    cases hy : Arm.unpack64 y with
    | none => rfl
    | some b =>
      obtain ⟨ca,va⟩ := accepted_value hx
      obtain ⟨cb,vb⟩ := accepted_value hy
      rcases ca with ca|ca <;> rcases cb with cb|cb <;>
        simp [full_eq,isNaN,ca,cb,va,vb]

end SemanticFP.CompareSource

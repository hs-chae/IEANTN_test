import TinyTotal
import SemanticFP.SpecialSource

namespace AddOverflow
open SemanticFP SemanticFPInput Procedure

structure Policy where
  toInfinity : Bool
  exception : StatusSource.Exception
  forcedError : ℚ
  deriving DecidableEq

private def fromClause (rows : List Row) (mark : Row) (body : Reader α) : Option α :=
  (body.run (rows.dropWhile (· != mark))).map Prod.fst

private def even : Reader Bool := do
  expect 8 (tokens! "when FPRounding_TIEEVEN")
  expect 12 (tokens! "round_up = ( error > 0.5 || ( error == 0.5 && int_mant < 0 > == '1' ) ) ;")
  match (← one 12 (tokens! "overflow_to_inf = ? ;")) with
  | "TRUE" => return true | "FALSE" => return false | _ => failure

private def overflow : Reader (StatusSource.Exception × ℚ) := do
  expect 12 (tokens! "result = if overflow_to_inf then FPInfinity ( sign ) else FPMaxNormal ( sign ) ;")
  let name ← one 12 (tokens! "FPProcessException ( ? , fpcr ) ;")
  let exc ← liftValue (match name with
    | "FPExc_Overflow" => some StatusSource.Exception.overflow
    | "FPExc_Underflow" => some StatusSource.Exception.underflow
    | _ => none)
  match (← one 12 (tokens! "error = ? ;")) with
  | "1.0" => return (exc,1) | "0.0" => return (exc,0) | _ => failure

def parsePolicy (rows : List Row) : Option Policy := do
  let inf ← fromClause rows (8,tokens! "when FPRounding_TIEEVEN") even
  let (exc,err) ← fromClause rows (12,tokens! "result = if overflow_to_inf then FPInfinity ( sign ) else FPMaxNormal ( sign ) ;") overflow
  return ⟨inf,exc,err⟩

set_option maxRecDepth 65536
set_option cbv.maxSteps 6000000
theorem parsed : parsePolicy rowsFPRound=some ⟨true,.overflow,1⟩ := by cbv

def policy := (parsePolicy rowsFPRound).get (by rw [parsed]; rfl)
theorem policy_eq : policy=⟨true,.overflow,1⟩ := by simp [policy,parsed]

def effect (p : Policy) (sign : Bool) (fpcr : UInt32) (fpsr : Nat) : Option (UInt64 × Nat) := do
  let w := SpecialSource.encode (if p.toInfinity then .infinity else .maximum) sign
  let .a64 post ← RegisterSource.a64 p.exception fpcr fpsr | none
  let final ← if p.forcedError≠0 then do
    let .a64 s ← RegisterSource.a64 .inexact fpcr post | none
    some s
  else some post
  return (w,final)

def infinity (s : Bool) : UInt64 := if s then 0xfff0000000000000 else 0x7ff0000000000000

theorem effect_eq (s : Bool) (fpsr : Nat) :
    effect policy s 0 fpsr=some (infinity s,(fpsr ||| 4) ||| 16) := by
  simp [effect,policy_eq,SpecialSource.encode_eq,RegisterSource.a64_eq,StatusSource.process_eq,StatusSource.bitPosition,infinity]

/-- With only the forced error changed, overflow still occurs but IXC is lost. -/
theorem forced_error_matters : effect ⟨true,.overflow,0⟩ false 0 0=some (infinity false,4) ∧
    effect policy false 0 0=some (infinity false,20) := by
  constructor
  · simp [effect,SpecialSource.encode_eq,RegisterSource.a64_eq,StatusSource.process_eq,StatusSource.bitPosition,infinity]
  · exact effect_eq false 0

end AddOverflow

import SemanticFP.NaNSource
import SemanticFP.ExceptionalGuards
import SemanticFPInput.Operators

namespace SemanticFP.OperandBody
open Procedure Arm UnpackSource SemanticFPInput

inductive Sign | constant (b : Bool) | first | eor deriving DecidableEq, Repr
inductive Action | invalid | infinity (s : Sign) (divideIfFinite : Bool) | zero (s : Sign)
  deriving DecidableEq, Repr
structure Binary where
  branches : List (List String × Action)
  ordinary : Clause.Assign
  cancelTrue : Bool
  cancelFalse : Bool
  deriving DecidableEq, Repr

private def operandName : Operator → String
  | .add => "FPAdd" | .sub => "FPSub" | .mul => "FPMul" | .div => "FPDiv"
private def sum : Operator → Bool | .add | .sub => true | _ => false
def lines : Operator → List Row
  | .add => rowsFPAdd | .sub => rowsFPSub | .mul => rowsFPMul | .div => rowsFPDiv

private def raw (indent : Nat) : Reader (List String) := fun rows => do
  let (col,tokens)::rest := rows | none
  ensure (indent==col)
  return (tokens,rest)

private def setSign : List String → Option Sign
  | ["sign1"] => some .first
  | ["sign1","EOR","sign2"] => some .eor
  | ["'0'"] => some (.constant false)
  | ["'1'"] => some (.constant true)
  | _ => none

private def action : Reader Action := do
  let tokens ← raw 12
  if tokens = (tokens! "result = FPDefaultNaN ( ) ;") then
    expect 12 (tokens! "FPProcessException ( FPExc_InvalidOp , fpcr ) ;")
    return .invalid
  let "result"::"="::helper::"("::args := tokens | failure
  let sign ← liftValue (setSign (args.take (args.length-2)))
  liftValue (ensure (args.drop (args.length-2) == [")",";"]))
  if helper="FPZero" then return .zero sign
  liftValue (ensure (helper=="FPInfinity"))
  let rows ← get
  let post := (12,(tokens! "if ! inf1 then FPProcessException ( FPExc_DivideByZero , fpcr ) ;"))
  let dz := rows.head? == some post
  if dz then let _ ← raw 12; pure ()
  return .infinity sign dz

private def branch (keyword : String) : Reader (List String × Action) := do
  let pred ← raw 8
  liftValue (ensure (pred.head? == some keyword && pred.getLast? == some "then"))
  return (pred,← action)

def parser (op : Operator) : Reader Binary := do
  expect 0 ((tokens! "bits ( N )") ++ [operandName op] ++ (tokens! "( bits ( N ) op1 , bits ( N ) op2 , FPCRType fpcr )"))
  expect 4 (tokens! "assert N IN { 16 , 32 , 64 } ;")
  if sum op then expect 4 (tokens! "rounding = FPRoundingMode ( fpcr ) ;")
  expect 4 (tokens! "( type1 , sign1 , value1 ) = FPUnpack ( op1 , fpcr ) ;")
  expect 4 (tokens! "( type2 , sign2 , value2 ) = FPUnpack ( op2 , fpcr ) ;")
  expect 4 (tokens! "( done , result ) = FPProcessNaNs ( type1 , type2 , op1 , op2 , fpcr ) ;")
  expect 4 (tokens! "if ! done then")
  for (which,tag) in [("inf","FPType_Infinity"),("zero","FPType_Zero")] do
    let one := [which++"1","=","(","type1","==",tag,")",";"]
    let two := [which++"2","=","(","type2","==",tag,")",";"]
    if op=.add then expect 8 (one++two)
    else expect 8 one; expect 8 two
  let bs ← (if sum op then ["if","elsif","elsif","elsif"] else ["if","elsif","elsif"]).mapM branch
  expect 8 (tokens! "else")
  let stmt ← raw 12
  let expr ← liftValue (Clause.parseArithmetic (" ".intercalate stmt))
  let signs ← if sum op then do
    expect 12 (tokens! "if result_value == 0.0 then")
    let [t,f] ← takeRow 16 (tokens! "result_sign = if rounding == FPRounding_NEGINF then ? else ? ;") | failure
    expect 16 (tokens! "result = FPZero ( result_sign ) ;")
    expect 12 (tokens! "else")
    expect 16 (tokens! "result = FPRound ( result_value , fpcr , rounding ) ;")
    pure (← bit t,← bit f)
    else pure (false,false)
  expect 4 (tokens! "return result ;")
  return ⟨bs,expr,signs.1,signs.2⟩

def actions : Operator → List Action
  | .add | .sub => [.invalid,.infinity (.constant false) false,.infinity (.constant true) false,.zero .first]
  | .mul => [.invalid,.infinity .eor false,.zero .eor]
  | .div => [.invalid,.infinity .eor true,.zero .eor]

def arithmetic : Operator → Clause.Assign
  | .add => .value (.binary .add .operand1 .operand2) | .sub => .value (.binary .sub .operand1 .operand2)
  | .mul => .round (.binary .mul .operand1 .operand2) | .div => .round (.binary .div .operand1 .operand2)

/-- The original guard expressions occur verbatim, with their tokens associated
with the selected consequent. Reinterpret those tokens through the guard parser. -/
def guards (b : Binary) : Option (List Guard.Expr) :=
  b.branches.mapM fun p => Guard.parse (" ".intercalate p.1)

def project (b : Binary) : List Action × Clause.Assign × Bool × Bool :=
  (b.branches.map Prod.snd,b.ordinary,b.cancelTrue,b.cancelFalse)

set_option maxRecDepth 65536
set_option cbv.maxSteps 8000000
set_option maxHeartbeats 0
theorem body_parses (op : Operator) :
    (readAll (parser op) (lines op)).map project = some (actions op,arithmetic op,sum op,false) := by
  cases op <;> cbv

def body (op : Operator) := (readAll (parser op) (lines op)).get (by
  have h := body_parses op
  cases e : readAll (parser op) (lines op) with
  | some b => rfl
  | none => simp [e] at h)

theorem body_fields (op : Operator) : project (body op) = (actions op,arithmetic op,sum op,false) := by
  have h := body_parses op
  have g (o : Option Binary) (has : o.isSome) (v) (eq : o.map project = some v) :
      project (o.get has)=v := by
    cases o <;> simp_all
  exact g _ _ _ h

end SemanticFP.OperandBody

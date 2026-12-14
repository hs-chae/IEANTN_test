import SemanticFP.Procedure
import SemanticFP.Arithmetic
import ScalarXML

namespace OriginalClosure.Scalar
open SemanticFP.Procedure SemanticFP.Arm
open FreshFP.Float64

abbrev Box := Nat × Nat × String × String

def diagram : BinOp → List Box
  | .add => ScalarXML.diagramAdd | .sub => ScalarXML.diagramSub
  | .mul => ScalarXML.diagramMul | .div => ScalarXML.diagramDiv

def decodeRows : BinOp → List Row
  | .add => ScalarXML.decodeAdd | .sub => ScalarXML.decodeSub
  | .mul => ScalarXML.decodeMul | .div => ScalarXML.decodeDiv

def executeRows : BinOp → List Row
  | .add => ScalarXML.executeAdd | .sub => ScalarXML.executeSub
  | .mul => ScalarXML.executeMul | .div => ScalarXML.executeDiv

structure Encoding where
  mask : Nat
  value : Nat
  deriving DecidableEq, Repr, Inhabited

private def digit (s : Nat) : Char → Option Nat
  | '0' => some (2*s) | '1' => some (2*s+1) | _ => none

/-- The boxes must partition all 32 bits in decreasing order. Specialize only
    the precision field; retain every possible vector register number. -/
def encoding (bs : List Box) : Option Encoding := do
  let mut next := 32
  let mut mask := 0
  let mut value := 0
  for (hi,width,name,bits) in bs do
    ensure (hi+1 == next && width > 0 && width ≤ next)
    next := next-width
    if !bits.isEmpty || name=="ftype" then
      let n ← if name=="ftype" then do
        ensure (bits.isEmpty && width==2)
        pure 1
      else do
        ensure (bits.length==width)
        bits.toList.foldlM digit 0
      mask := mask + (2^width-1)*2^next
      value := value + n*2^next
    else
      ensure (width==5 && ((name=="Rn" && next==5) || (name=="Rm" && next==16) || (name=="Rd" && next==0)))
  ensure (next==0)
  return ⟨mask,value⟩

inductive Variant | plain | subtract (on : Bool) | negate (on : Bool) deriving DecidableEq, Repr
private def mode (boxes : List Box) (name : String) : Reader Variant := do
  let box ← liftValue (boxes.find? (fun b => b.2.2.1=="op"))
  let enabled ← liftValue (match box.2.2.2 with | "1" => some true | "0" => some false | _ => none)
  match name with
  | "sub_op" => pure (.subtract enabled)
  | "negated" => pure (.negate enabled)
  | _ => failure

def sizeAndMode (boxes : List Box) : Reader (Nat × Variant) := do
  expect 0 (tokens! "integer d = UInt ( Rd ) ;")
  expect 0 (tokens! "integer n = UInt ( Rn ) ;")
  expect 0 (tokens! "integer m = UInt ( Rm ) ;")
  expect 0 (tokens! "integer datasize ;")
  expect 0 (tokens! "case ftype of")
  expect 4 (tokens! "when '00' datasize = 32 ;")
  let width ← nat (← one 4 (tokens! "when '01' datasize = ? ;"))
  expect 4 (tokens! "when '10' UNDEFINED ;")
  expect 4 (tokens! "when '11'")
  expect 8 (tokens! "if HaveFP16Ext ( ) then")
  expect 12 (tokens! "datasize = 16 ;")
  expect 8 (tokens! "else")
  expect 12 (tokens! "UNDEFINED ;")
  if (← get).isEmpty then return (width,.plain)
  let name ← one 0 (tokens! "boolean ? = ( op == '1' ) ;")
  return (width,← mode boxes name)

private def helper (depth : Nat) : Reader Operator := do
  match ← one depth (tokens! "result = ? ( operand1 , operand2 , FPCR ) ;") with
  | "FPAdd" => pure .add | "FPSub" => pure .sub | "FPMul" => pure .mul | "FPDiv" => pure .div
  | _ => failure

def operation (v : Variant) : Reader Operator := do
  expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( ) ;")
  expect 0 (tokens! "bits ( datasize ) result ;")
  expect 0 (tokens! "bits ( datasize ) operand1 = V [ n ] ;")
  expect 0 (tokens! "bits ( datasize ) operand2 = V [ m ] ;")
  let op ← match v with
    | .plain => helper 0
    | .subtract takeSub => do
      expect 0 (tokens! "if sub_op then")
      let t ← helper 4
      expect 0 (tokens! "else")
      let f ← helper 4
      pure (if takeSub then t else f)
    | .negate neg => do
      let f ← helper 0
      expect 0 (tokens! "if negated then result = FPNeg ( result ) ;")
      if neg then failure else pure f
  expect 0 (tokens! "V [ d ] = result ;")
  return op

def parse (op : BinOp) : Option (Encoding × Nat × Operator) := do
  let e ← encoding (diagram op)
  let (w,v) ← readAll (sizeAndMode (diagram op)) (decodeRows op)
  let f ← readAll (operation v) (executeRows op)
  return (e,w,f)

def tag : BinOp → Nat
  | .add => 0x1e602800 | .sub => 0x1e603800 | .mul => 0x1e600800 | .div => 0x1e601800

set_option cbv.maxSteps 5000000
theorem source_parse (op : BinOp) : parse op=some (⟨0xffe0fc00,tag op⟩,64,SemanticFP.translate op) := by
  cases op <;> cbv

def plan (op : BinOp) := (parse op).get (by rw [source_parse]; rfl)
theorem plan_eq (op : BinOp) : plan op=(⟨0xffe0fc00,tag op⟩,64,SemanticFP.translate op) := by
  simp [plan,source_parse]

end OriginalClosure.Scalar

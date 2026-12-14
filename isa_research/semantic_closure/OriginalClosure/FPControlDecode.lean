import OriginalClosure.ScalarDecode
import ControlXML
namespace OriginalClosure.FPControl
open SemanticFP.Procedure
open OriginalClosure.Scalar (Encoding)

inductive Form | compareRegs | compareZero | select deriving DecidableEq, Repr

def tables : Form → List ControlXML.Box × List ControlXML.Box
  | .compareRegs => (ControlXML.classCmp,ControlXML.FCMPE_D_floatcmp)
  | .compareZero => (ControlXML.classCmp,ControlXML.FCMPE_DZ_floatcmp)
  | .select => (ControlXML.classSel,ControlXML.FCSEL_D_floatsel)

structure Diagram where
  code : Encoding
  fields : List (String × Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

private def combine (base overrideBit : Char) : Option (Option Bool) := do
  let bit := if overrideBit=='.' then base else overrideBit
  if base=='0' || base=='1' then ensure (base==bit)
  match bit with
  | '.' | 'x' => return none
  | '0' | 'z' => return some false
  | '1' => return some true
  | _ => none

/-- A blank child cell inherits its class bit. A 'z' cell selects the named
    zero-register-field encoding printed in the architecture diagram. -/
def diagram (base patch : List ControlXML.Box) : Option Diagram := do
  let mut next := 32
  let mut m := 0
  let mut v := 0
  let mut fields := []
  for (hi,width,name,bits) in base do
    ensure (hi+1==next && width>0 && width≤next && bits.length==width)
    next := next-width
    let overrides := patch.filter (fun x => x.1==hi)
    let overlay ← match overrides with
      | [] => pure (List.replicate width '.')
      | [(_,cw,cn,cs)] => do ensure (cw==width && cn==name && cs.length==width); pure cs.toList
      | _ => none
    if !name.isEmpty then fields := (name,next,width)::fields
    for (b,e) in bits.toList.zip overlay do
      match ← combine b e with
      | none => m := 2*m; v := 2*v
      | some val => m := 2*m+1; v := 2*v+val.toNat
  ensure (next==0 && patch.all (fun p => base.any (fun b => b.1==p.1)))
  return ⟨⟨m,v⟩,fields⟩

structure Op where
  size : Nat
  signalBit : Option Nat
  zeroBit : Option Nat
  trueReg : String
  falseReg : String
  deriving DecidableEq, Repr, Inhabited

private def width64 : Reader Nat := do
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
  pure width

def parsed (form : Form) : Option Op := do
  let sel := form==.select
  let (width,signal,zero) ← readAll (do
    if sel then expect 0 (tokens! "integer d = UInt ( Rd ) ;")
    expect 0 (tokens! "integer n = UInt ( Rn ) ;")
    expect 0 (tokens! "integer m = UInt ( Rm ) ;")
    let size ← width64
    if sel then
      expect 0 (tokens! "bits ( 4 ) condition = cond ;")
      return (size,none,none)
    let sig ← nat (← one 0 (tokens! "boolean signal_all_nans = ( opc < ? > == '1' ) ;"))
    let zr ← nat (← one 0 (tokens! "boolean cmp_with_zero = ( opc < ? > == '1' ) ;"))
    return (size,some sig,some zr)) (if sel then ControlXML.decodeSel else ControlXML.decodeCmp)
  let (lhs,rhs) ← readAll (do
    expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( ) ;")
    if sel then
      expect 0 (tokens! "bits ( datasize ) result ;")
      let [l,r] ← takeRow 0 (tokens! "result = if ConditionHolds ( condition ) then V [ ? ] else V [ ? ] ;") | failure
      expect 0 (tokens! "V [ d ] = result ;")
      return (l,r)
    let l ← one 0 (tokens! "bits ( datasize ) operand1 = V [ ? ] ;")
    expect 0 (tokens! "bits ( datasize ) operand2 ;")
    let r ← one 0 (tokens! "operand2 = if cmp_with_zero then FPZero ( '0' ) else V [ ? ] ;")
    expect 0 (tokens! "PSTATE . < N , Z , C , V > = FPCompare ( operand1 , operand2 , signal_all_nans , FPCR ) ;")
    return (l,r)) (if sel then ControlXML.executeSel else ControlXML.executeCmp)
  pure ⟨width,signal,zero,lhs,rhs⟩

set_option cbv.maxSteps 6000000

def code : Form → Encoding
  | .compareRegs => ⟨0xffe0fc1f,0x1e602010⟩
  | .compareZero => ⟨0xfffffc1f,0x1e602018⟩
  | .select => ⟨0xffe00c00,0x1e600c00⟩

def fields : Form → List (String × Nat × Nat)
  | .select => [("Rd",0,5),("Rn",5,5),("cond",12,4),("Rm",16,5),("ftype",22,2),("S",29,1),("M",31,1)]
  | _ => [("opc",3,2),("Rn",5,5),("op",14,2),("Rm",16,5),("ftype",22,2),("S",29,1),("M",31,1)]

theorem diagram_checked (f : Form) : diagram (tables f).1 (tables f).2=some ⟨code f,fields f⟩ := by
  cases f <;> cbv

theorem operation_checked (f : Form) : parsed f=some (if f=.select then ⟨64,none,none,"n","m"⟩
    else ⟨64,some 1,some 0,"n","m"⟩) := by cases f <;> cbv

def layout (f : Form) := (diagram (tables f).1 (tables f).2).get (by rw [diagram_checked]; rfl)
def op (f : Form) := (parsed f).get (by rw [operation_checked]; rfl)

theorem layout_eq (f : Form) : layout f=⟨code f,fields f⟩ := by simp [layout,diagram_checked]
theorem op_eq (f : Form) : op f = (if f=.select then ⟨64,none,none,"n","m"⟩ else ⟨64,some 1,some 0,"n","m"⟩) := by
  simp [op,operation_checked]

def accepts (f : Form) (w : BitVec 32) :=
  w &&& BitVec.ofNat 32 (layout f).code.mask == BitVec.ofNat 32 (layout f).code.value

def bits (f : Form) (name : String) (w : BitVec 32) : Option Nat := do
  let (_,lo,len) ← (layout f).fields.find? (fun k => k.1==name)
  return (w.extractLsb' lo len).toNat

end OriginalClosure.FPControl

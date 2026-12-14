import OriginalClosure.FPControlDecode
import SemanticFP.Arithmetic
import VectorXML

namespace OriginalClosure.Vector
open SemanticFP Procedure

inductive Form | add | mul deriving DecidableEq, Repr

def diagram (f : Form) := match f with
  | .add => FPControl.diagram VectorXML.classAdd VectorXML.encodingAdd
  | .mul => FPControl.diagram VectorXML.classMul VectorXML.encodingMul

def fields : List (String × Nat × Nat) :=
  [("Rd",0,5),("Rn",5,5),("opcode",11,5),("Rm",16,5),("sz",22,1),("U",29,1),("Q",30,1)]

def tag : Form → Nat | .add => 0x0e20d400 | .mul => 0x2e20dc00

set_option cbv.maxSteps 5000000
theorem diagram_parsed (f : Form) :
    diagram f=some ⟨⟨0xbfa0fc00,tag f⟩,fields⟩ := by cases f <;> cbv

def layout (f : Form) := (diagram f).get (by rw [diagram_parsed]; rfl)
theorem layout_eq (f : Form) : layout f=⟨⟨0xbfa0fc00,tag f⟩,fields⟩ := by simp [layout,diagram_parsed]

structure Shape where
  base : Nat
  wide : Nat
  narrow : Nat
  reserved : String
  hasPair : Bool
  deriving DecidableEq, Repr

private def parseShape (isAdd : Bool) : Reader Shape := do
  expect 0 (tokens! "integer d = UInt ( Rd ) ;")
  expect 0 (tokens! "integer n = UInt ( Rn ) ;")
  expect 0 (tokens! "integer m = UInt ( Rm ) ;")
  let res ← one 0 (tokens! "if sz : Q == ? then UNDEFINED ;")
  let base ← nat (← one 0 (tokens! "integer esize = ? < < UInt ( sz ) ;"))
  let [wide,narrow] ← takeRow 0 (tokens! "integer datasize = if Q == '1' then ? else ? ;") | failure
  expect 0 (tokens! "integer elements = datasize DIV esize ;")
  if isAdd then expect 0 (tokens! "boolean pair = ( U == '1' ) ;")
  return ⟨base,← nat wide,← nat narrow,res,isAdd⟩

def shape (f : Form) := readAll (parseShape (f==.add)) (if f=.add then VectorXML.decodeAdd else VectorXML.decodeMul)
theorem shape_parsed (f : Form) : shape f=some ⟨32,128,64,"'10'",f==.add⟩ := by cases f <;> cbv

/-- Width and lane count also expose the reserved sz:Q case of the original class. -/
def geometry (f : Form) (sz q : Bool) : Option (Nat × Nat × Nat) := do
  let a ← shape f
  let pattern := if sz then (if q then "'11'" else "'10'") else (if q then "'01'" else "'00'")
  guard (pattern≠a.reserved)
  let size := a.base <<< sz.toNat
  let width := if q then a.wide else a.narrow
  return (size,width,width/size)

theorem formats (f : Form) (sz q : Bool) : geometry f sz q=
    (if sz then (if q then some (64,128,2) else none)
     else if q then some (32,128,4) else some (32,64,2)) := by
  cases sz <;> cases q <;> simp [geometry,shape_parsed]

structure Body where
  op : Arm.Operator
  leftReg : String
  rightReg : String
  dstReg : String
  leftVec : String
  rightVec : String
  start : Nat
  below : Nat
  deriving DecidableEq, Repr

private def helper : String → Reader Arm.Operator
  | "FPAdd" => pure .add | "FPMul" => pure .mul | _ => failure

private def parseBody (isAdd : Bool) : Reader Body := do
  expect 0 (tokens! "CheckFPAdvSIMDEnabled64 ( ) ;")
  let left ← one 0 (tokens! "bits ( datasize ) operand1 = V [ ? ] ;")
  let right ← one 0 (tokens! "bits ( datasize ) operand2 = V [ ? ] ;")
  expect 0 (tokens! "bits ( datasize ) result ;")
  if isAdd then expect 0 (tokens! "bits ( 2 * datasize ) concat = operand2 : operand1 ;")
  expect 0 (tokens! "bits ( esize ) element1 ;")
  expect 0 (tokens! "bits ( esize ) element2 ;")
  let [start,below] ← takeRow 0 (tokens! "for e = ? to elements - ?") | failure
  if isAdd then
    expect 4 (tokens! "if pair then")
    expect 8 (tokens! "element1 = Elem [ concat , 2 * e , esize ] ;")
    expect 8 (tokens! "element2 = Elem [ concat , ( 2 * e ) + 1 , esize ] ;")
    expect 4 (tokens! "else")
  let k := if isAdd then 8 else 4
  let l ← one k (tokens! "element1 = Elem [ ? , e , esize ] ;")
  let r ← one k (tokens! "element2 = Elem [ ? , e , esize ] ;")
  let op ← helper (← one 4 (tokens! "Elem [ result , e , esize ] = ? ( element1 , element2 , FPCR ) ;"))
  let dest ← one 0 (tokens! "V [ ? ] = result ;")
  return ⟨op,left,right,dest,l,r,← nat start,← nat below⟩

def body (f : Form) := readAll (parseBody (f==.add)) (if f=.add then VectorXML.executeAdd else VectorXML.executeMul)
def operator : Form → Arm.Operator | .add => .add | .mul => .mul

theorem body_parsed (f : Form) : body f=some ⟨operator f,"n","m","d","operand1","operand2",0,1⟩ := by
  cases f <;> cbv

def getField (f : Form) (key : String) (w : BitVec 32) : Option Nat := do
  let (_,low,len) ← (layout f).fields.find? (fun x => x.1==key)
  return (w.extractLsb' low len).toNat

/-- Check the complete encoding and resolve the actual three named register operands. -/
def resolve (f : Form) (w : BitVec 32) : Option (Nat × Nat × Nat × Nat) := do
  let rule := (layout f).code
  guard (w.toNat &&& rule.mask=rule.value)
  let sz ← getField f "sz" w
  let q ← getField f "Q" w
  let u ← getField f "U" w
  let (size,width,count) ← geometry f (sz==1) (q==1)
  guard (size=64 && width=128)
  let dec ← shape f
  guard (!(dec.hasPair && u==1))
  let program ← body f
  let field := fun reg => if reg=="n" then "Rn" else if reg=="m" then "Rm" else if reg=="d" then "Rd" else ""
  let left ← getField f (field program.leftReg) w
  let right ← getField f (field program.rightReg) w
  let dest ← getField f (field program.dstReg) w
  return (dest,left,right,count)

end OriginalClosure.Vector

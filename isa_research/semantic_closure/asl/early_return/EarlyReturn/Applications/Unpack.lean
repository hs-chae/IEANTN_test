import EarlyReturn.Behavior
import SemanticFP.UnpackSource

namespace EarlyReturn.Applications.Unpack
open SemanticFP SemanticFP.UnpackSource SemanticFPInput

inductive Cell | kind (k : Kind) | sign (b : Bool) | number (r : ℚ)
inductive Which | base | wrapper

def terminal (which : Which) : Option (List String) := do
  let rows := match which with | .base => rowsFPUnpackBase | .wrapper => rowsFPUnpack
  let (4,["return","(",k,",",s,",",v,")",";"]) ← rows.getLast? | none
  return [k,s,v]

theorem terminals : terminal .base = some ["fptype","sign","value"] ∧
    terminal .wrapper = some ["fp_type","sign","value"] := by decide +kernel

private def operand (which : Which) (frame : Outcome) (name : String) (_ : Unit) : Result Unit Unit (Value Cell) :=
  if name == (match which with | .base => "fptype" | .wrapper => "fp_type") then .ok () (.scalar (.kind frame.cls))
  else if name == "sign" then .ok () (.scalar (.sign frame.sign))
  else if name == "value" then .ok () (.scalar (.number frame.value))
  else .stop () (.error ())

def returned (which : Which) (frame : Outcome) : Option Outcome := do
  let names ← terminal which
  let .ok _ [.scalar (.kind kind),.scalar (.sign sign),.scalar (.number value)] ←
    interpreted (operand which frame) () (.tuple names) | none
  return {frame with cls := kind,sign,value}

theorem returned_eq (which : Which) (frame : Outcome) : returned which frame = some frame := by
  cases which <;> simp only [returned,terminals.1,terminals.2,Option.bind_some,interpreted,bindings.1]
  all_goals rfl

private def deliver (which : Which) (frame : Outcome) := (returned which frame).get (by rw [returned_eq]; rfl)
private theorem delivered (which : Which) (frame : Outcome) : deliver which frame = frame := by simp [deliver,returned_eq]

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
  deliver .base ⟨result.1,sign,if sign=p.signWhen then -result.2.1 else result.2.1,e,f,result.2.2⟩

theorem execute_eq : execute = SemanticFP.UnpackSource.execute := by
  funext p w f
  unfold execute SemanticFP.UnpackSource.execute
  apply delivered

def wrapper (w : UInt64) (actual : SemanticFP.UnpackSource.Control) : Outcome :=
  let c := { actual with ahp := program.ahp }
  deliver .wrapper (execute program w c.fz)

theorem wrapper_eq : wrapper = callWrapper := by
  funext w c; simp [wrapper,callWrapper,execute_eq,delivered]

end EarlyReturn.Applications.Unpack

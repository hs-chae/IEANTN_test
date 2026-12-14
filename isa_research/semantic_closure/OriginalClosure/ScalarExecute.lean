import OriginalClosure.ScalarPorts
import SemanticFP.OperandAccuracy
import SemanticFP.RegisterSource

namespace OriginalClosure.Scalar
open SemanticFP SemanticFP.Arm FreshFP.Float64

inductive Outcome (words : Nat) where
  | trap (target : Fin 4)
  | outside
  | write (dst : Fin words → UInt64) (fpsr : Nat)

structure Setup where
  controls : Controls
  fpcr : UInt32
  sve : Bool
  zeroUpper : Bool
  vl : Nat

/-- The caller supplies the full physical vectors. Resolve access before reading
    the operands, evaluate the parsed scalar helper, then write the destination. -/
def execute {words : Nat} (spec : Setup) (op : BinOp) (d n m : Fin 32)
    (z : Fin 32 → Fin words → UInt64) (nonempty : 0<words) (fpsr : Nat) : Outcome words :=
  match trapTarget spec.controls with
  | some level => .trap level
  | none =>
    if spec.fpcr != 0 then .outside else
    match sourceBinary (plan op).2.2 (z n ⟨0,nonempty⟩) (z m ⟨0,nonempty⟩) with
    | none => .outside
    | some (value,inexact) => .write (writeZ (z d) value spec.sve spec.zeroUpper spec.vl)
        (RegisterSource.inexactFPSR fpsr inexact)

def install {words : Nat} (z : Fin 32 → Fin words → UInt64) (d : Fin 32)
    (dst : Fin words → UInt64) (k : Fin 32) := if k=d then dst else z k

theorem trap_first {words : Nat} (spec : Setup) (op : BinOp) (d n m : Fin 32)
    (z : Fin 32 → Fin words → UInt64) (pos : 0<words) (fpsr : Nat) (target : Fin 4)
    (takes : expectedTarget spec.controls=some target) :
    execute spec op d n m z pos fpsr=.trap target := by simp [execute,trap_classification,takes]

theorem success_iff {words : Nat} (spec : Setup) (op : BinOp) (d n m : Fin 32)
    (z : Fin 32 → Fin words → UInt64) (pos : 0<words) (fpsr outStatus : Nat)
    (dst : Fin words → UInt64) :
    execute spec op d n m z pos fpsr=.write dst outStatus ↔
    expectedTarget spec.controls=none ∧ spec.fpcr=0 ∧ ∃ v ix,
      sourceBinary (translate op) (z n ⟨0,pos⟩) (z m ⟨0,pos⟩)=some (v,ix) ∧
      dst=writeZ (z d) v spec.sve spec.zeroUpper spec.vl ∧ outStatus=Arm.updateFPSR fpsr ix := by
  cases t : expectedTarget spec.controls with
  | some target => simp [execute,trap_classification,t]
  | none =>
    by_cases f : spec.fpcr=0
    · cases val : sourceBinary (translate op) (z n ⟨0,pos⟩) (z m ⟨0,pos⟩) with
      | none => simp [execute,trap_classification,t,f,plan_eq,val]
      | some v =>
        obtain ⟨v,ix⟩ := v
        cases ix <;> simp [execute,trap_classification,t,f,plan_eq,val,RegisterSource.inexact_eq,eq_comm]
    · simp [execute,trap_classification,t,f]

theorem write_frame {words : Nat} (spec : Setup) (op : BinOp) (d n m : Fin 32)
    (z : Fin 32 → Fin words → UInt64) (pos : 0<words) (fpsr outStatus : Nat)
    (dst : Fin words → UInt64) (step : execute spec op d n m z pos fpsr=.write dst outStatus)
    (vl : 2≤spec.vl) :
    ∃ v ix, sourceBinary (translate op) (z n ⟨0,pos⟩) (z m ⟨0,pos⟩)=some (v,ix) ∧
      outStatus=Arm.updateFPSR fpsr ix ∧
      (∀ k, k≠d → install z d dst k=z k) ∧
      (∀ j : Fin words, j.val<2 → install z d dst d j=if j.val=0 then v else 0) := by
  obtain ⟨_,_,v,ix,arithmetic,rfl,status⟩ := (success_iff ..).mp step
  exact ⟨v,ix,arithmetic,status,fun k h => by simp [install,h],
    fun j h => by simpa [install] using low128 (z d) v spec.sve spec.zeroUpper spec.vl vl j h⟩

/-- Ordinary EL0 profile. No EL2 or EL3 trap applies and CPACR permits
    floating arithmetic. Both architectural upper-register choices remain free. -/
def el0 : Controls := ⟨0,false,3,false,false,false,false,0,false,false,false⟩
theorem el0_open : expectedTarget el0=none := by decide

def profile (choice : Bool) : Setup := ⟨el0,0,false,choice,2⟩

def observed (op : BinOp) (choice : Bool) (d n m : Fin 32)
    (z : Fin 32 → Fin 2 → UInt64) (fpsr : Nat) : Option (UInt64 × UInt64 × Nat) :=
  match execute (profile choice) op d n m z (by decide) fpsr with
  | .write dst status => some (dst 0,dst 1,status)
  | _ => none

theorem observed_eq (op : BinOp) (choice : Bool) (d n m : Fin 32) (z : Fin 32 → Fin 2 → UInt64)
    (fpsr : Nat) : observed op choice d n m z fpsr =
      (sourceBinary (translate op) (z n 0) (z m 0)).map
        (fun (v,ix) => (v,0,RegisterSource.inexactFPSR fpsr ix)) := by
  cases h : sourceBinary (translate op) (z n 0) (z m 0) with
  | none => simp [observed,execute,profile,trap_classification,el0_open,plan_eq,h]
  | some p =>
    obtain ⟨v,ix⟩ := p
    have lo := low128 (z d) v false choice 2 (by decide) (0 : Fin 2) (by decide)
    have hi := low128 (z d) v false choice 2 (by decide) (1 : Fin 2) (by decide)
    simp [observed,execute,profile,trap_classification,el0_open,plan_eq,h,lo,hi]

end OriginalClosure.Scalar

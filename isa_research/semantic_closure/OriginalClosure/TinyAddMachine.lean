import OriginalClosure.TinyPhysical
import TinyTotal

namespace OriginalClosure.TinyWorkload
open FreshFP SemanticFP ExactTiny

/-- Classification from an actual fetch is enough to recover the old table entry.
    Registers, flags and data are unrestricted. -/
theorem strict_site {raw d n m} (s : Strict.State)
    (fetched : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some raw)
    (form : Scalar.Raw.decode (some raw)=some (.add,d,n,m)) :
    Nu.current strictNu FPControl.strictCode s=some (.bin .add d n m) := by
  have e := Scalar.Raw.at_pc Scalar.Raw.nu_table Scalar.Raw.nu_size rfl ((s.pc-strictNu.textBase).toNat/4)
  rw [fetched,form] at e
  change some (Float64.BinOp.add,d,n,m)=Scalar.Raw.nuTag (Nu.current strictNu FPControl.strictCode s) at e
  cases pc : Nu.current strictNu FPControl.strictCode s with
  | none => simp [pc,Scalar.Raw.nuTag] at e
  | some ins =>
    cases ins <;> simp [pc,Scalar.Raw.nuTag] at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem scalar_reference {raw d n m} (s : Strict.State)
    (fetched : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some raw)
    (form : Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (choice : Bool) :
    nu choice s=ExactTiny.scalarWith ExactTiny.lane d n m s := by
  have pc := strict_site s fetched form
  have index := pc
  unfold Nu.current at index
  have status (ix : Bool) : RegisterSource.inexactFPSR s.fpsr ix=s.fpsr ||| (if ix then 16 else 0) := by
    cases ix <;> simp [RegisterSource.inexact_eq,Arm.updateFPSR]
  have old : Scalar.Raw.nu choice s=ExactTiny.scalarWith ExactTiny.oldLane d n m s := by
    rw [Scalar.Raw.nu_states choice s pc]
    have sourceOp : Float64.operate .add s.v[n]! s.v[m]! = Arm.sourceBinary .add s.v[n]! s.v[m]! :=
      (operate_eq_reference _ _ _).trans (Arm.binary_source_agrees _ _ _)
    by_cases al : s.pc.toNat%4=0
    · cases p : Arm.sourceBinary .add s.v[n]! s.v[m]! with
      | none => simp [Strict.tick,index,ExactTiny.scalarWith,ExactTiny.oldLane,al,sourceOp,p]
      | some z =>
        rcases z with ⟨v,ix⟩
        simp [Strict.tick,index,ExactTiny.scalarWith,ExactTiny.oldLane,al,sourceOp,p,status]
    · simp [Strict.tick,ExactTiny.scalarWith,al]
  unfold nu
  rw [old]
  cases prev : ExactTiny.scalarWith ExactTiny.oldLane d n m s with
  | none => simp [fetched,ExactTiny.scalarStep,form]
  | some t => exact (ExactTiny.scalar_preserves prev).symm

def finite (w : UInt64) := (UnpackSource.unpack w false).cls=.zero ∨ (UnpackSource.unpack w false).cls=.nonzero

def nearest (v : ℚ) (w : UInt64) := finite w ∧ ∀ other : UInt64, finite other →
    |v-(UnpackSource.unpack w false).value|≤|v-(UnpackSource.unpack other false).value|

theorem nearest_add {raw d n m} (s : Strict.State)
    (fetched : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some raw)
    (form : Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (choice : Bool)
    (aligned : s.pc.toNat%4=0) (a : ExactTiny.Normal s.v[n]!) (b : ExactTiny.Normal s.v[m]!)
    (range : |ExactTiny.sum s.v[n]! s.v[m]!|<ExactTiny.overflowMidpoint) :
    ∃ (w : UInt64) (ix : Bool), nu choice s=some {s with
      pc := s.pc+4
      v := s.v.set! d w
      fpsr := if ix then s.fpsr ||| 16 else s.fpsr} ∧ nearest (ExactTiny.sum s.v[n]! s.v[m]!) w := by
  obtain ⟨w,ix,act,wfinite,optimal⟩ := ExactTiny.returned_nearest a b s.fpsr range
  refine ⟨w,ix,?_,wfinite,optimal⟩
  simp [scalar_reference s fetched form,ExactTiny.scalarWith,aligned,act]

end OriginalClosure.TinyWorkload

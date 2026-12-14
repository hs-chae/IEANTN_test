import OriginalClosure.TinyAddMachine
import OriginalClosure.ImmediateApplication
import OverflowAdd

namespace OriginalClosure.NormalAddMachine
open FreshFP SemanticFP
set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

/-- The strict machine reads the source word before selecting the normal-input
    addition implementation. All other forms use the existing source-backed step. -/
def step (choice : Bool) (s : Strict.State) : Option Strict.State :=
  let raw := Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
  match Scalar.Raw.decode raw with
  | some (.add,d,n,m) => ExactTiny.scalarWith AddOverflow.lane d n m s
  | _ => ImmediateFloat.step choice s

theorem selected {raw d n m} (s : Strict.State) (choice : Bool)
    (fetch : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some raw)
    (op : Scalar.Raw.decode (some raw)=some (.add,d,n,m)) :
    step choice s=ExactTiny.scalarWith AddOverflow.lane d n m s := by simp [step,fetch,op]

private theorem extend_add {d n m s t}
    (done : ExactTiny.scalarWith ExactTiny.lane d n m s=some t) :
    ExactTiny.scalarWith AddOverflow.lane d n m s=some t := by
  by_cases al : s.pc.toNat%4=0
  · cases h : ExactTiny.lane s.v[n]! s.v[m]! s.fpsr with
    | none => simp [ExactTiny.scalarWith,al,h] at done
    | some v =>
      obtain ⟨w,status⟩ := v
      simpa [ExactTiny.scalarWith,al,AddOverflow.preserves h] using
        (by simpa [ExactTiny.scalarWith,al,h] using done :
          ({s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=status}:Strict.State)=t)
  · simp [ExactTiny.scalarWith,al] at done

theorem preserves {s t} (choice : Bool) (old : ImmediateFloat.step choice s=some t) : step choice s=some t := by
  cases fetch : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4) with
  | none => simpa [step,fetch,Scalar.Raw.decode] using old
  | some raw =>
    cases op : Scalar.Raw.decode (some raw) with
    | none => simpa [step,fetch,op] using old
    | some args =>
      obtain ⟨f,d,n,m⟩ := args
      cases f <;> try (solve | simpa [step,fetch,op] using old)
      case add =>
        rw [selected s choice fetch op]
        apply extend_add
        rw [ImmediateFloat.extended,TinyWorkload.scalar_reference s fetch op] at old
        exact old

abbrev write (s : Strict.State) (d : Nat) (w : UInt64) (status : Nat) : Strict.State :=
  {s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=status}

/-- Every pair of normal operands at a fetched scalar FADD has one result on
    the default control profile, including subnormal and signed overflow cases. -/
theorem classified {raw d n m} (s : Strict.State) (choice : Bool)
    (fetch : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some raw)
    (op : Scalar.Raw.decode (some raw)=some (.add,d,n,m)) (al : s.pc.toNat%4=0)
    (a : ExactTiny.Normal s.v[n]!) (b : ExactTiny.Normal s.v[m]!) :
    let value := ExactTiny.sum s.v[n]! s.v[m]!
    (|value|<ExactTiny.overflowMidpoint ∧ ∃ (w : UInt64) (ix : Bool),
      step choice s=some (write s d w (if ix then s.fpsr ||| 16 else s.fpsr)) ∧ TinyWorkload.nearest value w) ∨
    (ExactTiny.overflowMidpoint≤|value| ∧
      step choice s=some (write s d (AddOverflow.infinity (decide (value<0))) ((s.fpsr ||| 4) ||| 16))) := by
  dsimp only
  rw [selected s choice fetch op]
  obtain ⟨below,w,ix,run,wfinite,best⟩|⟨above,run⟩ := AddOverflow.classified a b s.fpsr
  · exact Or.inl ⟨below,w,ix,by simp [ExactTiny.scalarWith,al,run,write],wfinite,best⟩
  · exact Or.inr ⟨above,by simp [ExactTiny.scalarWith,al,run,write]⟩

theorem scheduled {k i s t} (choices : Nat → Strict.State → Bool)
    (run : Scalar.follow ImmediateFloat.step choices i k s=some t) :
    Scalar.follow step choices i k s=some t := by
  induction k generalizing i s with
  | zero => exact run
  | succ k ih =>
    cases st : ImmediateFloat.step (choices i s) s with
    | none => simp [Scalar.follow,st] at run
    | some u => simpa [Scalar.follow,preserves _ st] using (ih (by simpa [Scalar.follow,st] using run))

theorem strict_return (schedule : Nat → Strict.State → Bool) (i : Nat) :
    ∃ t, Scalar.follow step schedule i 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center:ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15<FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30<(633809324:ℝ)/10^15 := by
  obtain ⟨t,path,rest⟩ := ImmediateFloat.result schedule i
  exact ⟨t,scheduled schedule path,rest⟩

end OriginalClosure.NormalAddMachine

import OriginalClosure.NormalVectorMachine
import RawMachine
import RawOrder

namespace OriginalClosure.RawAddWorkloads
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT
set_option maxRecDepth 131072
set_option maxHeartbeats 7000000

/-- On a fetched scalar FADD, execute the released default-control Arm rules
    for every input pattern. Other fetched instructions retain their semantics. -/
def scalar (choice : Bool) (s : Strict.State) : Option Strict.State :=
  let fetch := Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
  match Scalar.Raw.decode fetch with
  | some (.add,d,n,m) => ExactTiny.scalarWith RawAdd.lane d n m s
  | _ => NormalAddMachine.step choice s

theorem scalar_action {w d n m} (choice : Bool) (s : Strict.State)
    (image : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some w)
    (op : Scalar.Raw.decode (some w)=some (.add,d,n,m)) :
    scalar choice s=RawAdd.scalarStep w s := by simp [scalar,image,op,RawAdd.scalarStep]

theorem scalar_keep {s t} (choice : Bool) (old : NormalAddMachine.step choice s=some t) :
    scalar choice s=some t := by
  simp only [scalar]
  split
  next d n m h =>
    apply RawAdd.scalar_preserve
    simpa only [NormalAddMachine.step,h] using old
  next => exact old

theorem scalar_outcome {w d n m} (choice : Bool) (s : Strict.State)
    (image : Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)=some w)
    (op : Scalar.Raw.decode (some w)=some (.add,d,n,m)) (al : s.pc.toNat%4=0) :
    ∃ bits mask, RawAdd.Allowed mask ∧ scalar choice s=
      some {s with pc:=s.pc+4,v:=s.v.set! d bits,fpsr:=s.fpsr ||| mask} := by
  rw [scalar_action choice s image op]
  exact RawAdd.scalar_total s op al

def vector (b : Bool) (seed : BitVec 128) (s : S) : Option S :=
  if NormalVectorMachine.fetch s=some NormalVectorMachine.raw then RawAdd.vectorStep NormalVectorMachine.raw s
  else NormalVectorMachine.step b seed s

theorem vector_keep {s t : S} (b : Bool) (seed : BitVec 128) (old : NormalVectorMachine.step b seed s=some t) :
    vector b seed s=some t := by
  by_cases hit : NormalVectorMachine.fetch s=some NormalVectorMachine.raw
  · have fields : Vector.resolve .add NormalVectorMachine.raw=some (0,4,2,2) := Vector.resolves .add 0 4 2
    simp only [NormalVectorMachine.step,hit,ite_true,AddOverflow.vectorStep,fields] at old
    simpa [vector,hit,RawAdd.vectorStep,fields] using (RawAdd.fft_preserve (by simpa using old) :
      ExactTiny.fftWith RawAdd.lane true 0 4 2 s=some t)
  · simpa [vector,hit] using old

theorem vector_outcome (b : Bool) (seed : BitVec 128) (s : S)
    (hit : NormalVectorMachine.fetch s=some NormalVectorMachine.raw) (al : s.pc.toNat%4=0) :
    ∃ lo hi a c, RawAdd.Allowed a ∧ RawAdd.Allowed c ∧ vector b seed s=some
      {vw {s with pc:=s.pc+4} 0 lo hi with fpsr:=(s.fpsr ||| a) ||| c} := by
  simp only [vector,hit,ite_true]
  exact RawAdd.vector_total s (Vector.resolves .add 0 4 2) al

theorem scalar_path {k i s t} (choices : Nat → Strict.State → Bool)
    (old : Scalar.follow NormalAddMachine.step choices i k s=some t) :
    Scalar.follow scalar choices i k s=some t := by
  induction k generalizing s i with
  | zero => exact old
  | succ k ih =>
    cases eq : NormalAddMachine.step (choices i s) s with
    | none => simp [Scalar.follow,eq] at old
    | some u => simpa [Scalar.follow,scalar_keep _ eq] using (ih (by simpa [Scalar.follow,eq] using old))

theorem vector_path {k i s t} (inputs : Nat → S → Bool × BitVec 128)
    (old : Vector.schedule NormalVectorMachine.step inputs i k s=some t) :
    Vector.schedule vector inputs i k s=some t := by
  induction k generalizing s i with
  | zero => exact old
  | succ k ih =>
    cases eq : NormalVectorMachine.step (inputs i s).1 (inputs i s).2 s with
    | none => simp [Vector.schedule,eq] at old
    | some u => simpa [Vector.schedule,vector_keep _ _ eq] using (ih (by simpa [Vector.schedule,eq] using old))

theorem strict_return (choices : Nat → Strict.State → Bool) (i : Nat) :
    ∃ t, Scalar.follow scalar choices i 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center:ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15<FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30<(633809324:ℝ)/10^15 := by
  obtain ⟨t,path,result⟩ := NormalAddMachine.strict_return choices i
  exact ⟨t,scalar_path choices path,result⟩

theorem polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule vector inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path,result⟩ := NormalVectorMachine.polynomial inputs i
  exact ⟨t,vector_path inputs path,result⟩

end OriginalClosure.RawAddWorkloads

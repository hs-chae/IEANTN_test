import TinyStep
import Subnormal
import OriginalClosure.DupApplication
import OriginalClosure.ScalarRawClosure

namespace OriginalClosure.TinyWorkload
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT

/-- Add the independently derived signed subnormal outcome to the existing partial
    scalar semantics. The raw word comes from this instruction's executable image. -/
def nu (choice : Bool) (s : Strict.State) : Option Strict.State :=
  (Scalar.Raw.nu choice s).orElse fun _ => do
    let raw ← Scalar.wordAt strictNu ((s.pc-strictNu.textBase).toNat/4)
    ExactTiny.scalarStep raw s

def fftAdd (l : Layout) (s : S) : Option S := do
  let raw ← Scalar.wordAt l.im ((s.pc-l.im.textBase).toNat/4)
  match Scalar.Raw.decode (some raw) with
  | some (.add,d,n,m) => ExactTiny.fftWith ExactTiny.lane false d n m s
  | _ => ExactTiny.vectorStep raw s

def vector (choice : Bool) (seed : BitVec 128) (s : S) : Option S :=
  (Dup.step choice seed s).orElse fun _ => fftAdd vectorLayout s

def process (choice : Bool) (seed : BitVec 128) (s : S) : Option S :=
  (Scalar.Raw.process seed choice s).orElse fun _ =>
    if s.pc≥ScalarProcess.startPC then fftAdd ScalarProcess.harnessLayout s
    else if s.pc≥ScalarProcess.base+0x44 then fftAdd FreshFP.Scalar.layout s else none

theorem keep_nu {s t} (choice : Bool) (ok : Scalar.Raw.nu choice s=some t) : nu choice s=some t := by
  simp [nu,ok]

theorem keep_vector {s t} (choice : Bool) (seed : BitVec 128) (ok : Dup.step choice seed s=some t) :
    vector choice seed s=some t := by simp [vector,ok]

theorem keep_process {s t} (choice : Bool) (seed : BitVec 128) (ok : Scalar.Raw.process seed choice s=some t) :
    process choice seed s=some t := by simp [process,ok]

private theorem follows {g f : Bool → Strict.State → Option Strict.State}
    (extend : ∀ {s t} b, g b s=some t → f b s=some t) (choices : Nat → Strict.State → Bool)
    {k i s t} (run : Scalar.follow g choices i k s=some t) : Scalar.follow f choices i k s=some t := by
  induction k generalizing i s with
  | zero => exact run
  | succ k ih =>
    cases h : g (choices i s) s with
    | none => simp [Scalar.follow,h] at run
    | some u =>
      simpa [Scalar.follow,extend _ h] using (ih (by simpa [Scalar.follow,h] using run))

private theorem scheduled {g f : Bool → BitVec 128 → S → Option S}
    (extend : ∀ {s t} b seed, g b seed s=some t → f b seed s=some t) (inputs : Nat → S → Bool × BitVec 128)
    {k i s t} (run : Vector.schedule g inputs i k s=some t) : Vector.schedule f inputs i k s=some t := by
  induction k generalizing i s with
  | zero => exact run
  | succ k ih =>
    cases h : g (inputs i s).1 (inputs i s).2 s with
    | none => simp [Vector.schedule,h] at run
    | some u =>
      simpa [Vector.schedule,extend _ _ h] using (ih (by simpa [Vector.schedule,h] using run))

theorem strict_return (choices : Nat → Strict.State → Bool) (i : Nat) :
    ∃ t, Scalar.follow nu choices i 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center:ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15<FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30<(633809324:ℝ)/10^15 := by
  obtain ⟨t,run,res⟩ := Scalar.Raw.strict_return choices i
  exact ⟨t,follows keep_nu choices run,res⟩

theorem vector_result (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule vector inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,run,rest⟩ := Dup.polynomial false inputs i
  have eq : Dup.amended false=Dup.step := funext fun b => funext fun v => Dup.amendment false b v
  rw [eq] at run
  exact ⟨t,scheduled keep_vector inputs run,rest⟩

theorem scalar_result (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule process inputs i 10814 ScalarProcess.initial=some t ∧
      FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,run,rest⟩ := Scalar.Raw.scheduled_write inputs i
  exact ⟨t,scheduled keep_process inputs run,rest⟩

end OriginalClosure.TinyWorkload

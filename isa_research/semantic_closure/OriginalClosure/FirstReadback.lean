import OriginalClosure.RawAddFFT
import OriginalClosure.StrictFlagHistory

namespace OriginalClosure.FirstReadback
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT

/-- A first hit may choose a different architectural outcome at every step.
    An arbitrary path reaching the boundary supplies no admission hypotheses. -/
inductive Execution {S C : Type} (step : C → S → Option S) (stop : S → Prop) : Nat → S → S → Prop
  | hit {s} : stop s → Execution step stop 0 s s
  | next {s u t n} (c : C) : ¬stop s → step c s=some u → Execution step stop n u t →
      Execution step stop (n+1) s t

def drive {S C : Type} (step : C → S → Option S) (policy : Nat → S → C) (i : Nat) : Nat → S → Option S
  | 0,s => some s
  | n+1,s => (step (policy i s) s).bind (drive step policy (i+1) n)

section Generic
variable {S C : Type} {step : C → S → Option S} {original : S → Option S} {valid stop : S → Prop}
variable (keep : ∀ {s t}, valid s → original s=some t → ∀ c, step c s=some t)
include keep

theorem realizes {n s t} (h : First original valid stop n s t) (policy : Nat → S → C) (i : Nat) :
    drive step policy i n s=some t ∧ Execution step stop n s t := by
  induction h generalizing i with
  | hit _ arrived => exact ⟨rfl,.hit arrived⟩
  | @next s u t n live ok act rest ih =>
    have edge := keep ok act (policy i s)
    obtain ⟨done,tail⟩ := ih (i+1)
    exact ⟨by simpa [drive,edge] using done,.next (policy i s) live edge tail⟩

theorem reflects {n s t} (h : First original valid stop n s t) {k u}
    (actual : Execution step stop k s u) : k=n ∧ u=t := by
  induction h generalizing k u with
  | hit _ arrived =>
    cases actual with
    | hit => exact ⟨rfl,rfl⟩
    | next _ live _ _ => exact (live arrived).elim
  | next live ok act rest ih =>
    cases actual with
    | hit arrived => exact (live arrived).elim
    | next c _ chosen tail =>
      cases Option.some.inj (chosen.symm.trans (keep ok act c))
      obtain ⟨len,eq⟩ := ih tail
      exact ⟨congrArg Nat.succ len,eq⟩

end Generic

private theorem nu_keep {s t} (valid : Nu.nuValid s) (src : Nu.nuStep s=some t) (b : Bool) :
    RawAddWorkloads.scalar b s=some t := by
  apply RawAddWorkloads.scalar_keep
  apply NormalAddMachine.preserves
  rw [ImmediateFloat.extended]
  apply TinyWorkload.keep_nu
  rwa [Scalar.Raw.nu_eq,FPControl.Raw.same,FPControl.valid_step _ _ valid]

theorem nu_first (policy : Nat → Strict.State → Bool) :
    ∃ t, (drive RawAddWorkloads.scalar policy 0 12245 Strict.nuStart=some t ∧
      Execution RawAddWorkloads.scalar Nu.atReturn 12245 Strict.nuStart t) ∧
      ∀ {k u}, Execution RawAddWorkloads.scalar Nu.atReturn k Strict.nuStart u → k=12245 ∧ u=t := by
  obtain ⟨t,p⟩ := Nu.firstReturn
  exact ⟨t,realizes nu_keep p policy 0,reflects nu_keep p⟩

theorem nu_readback {k u} (run : Execution RawAddWorkloads.scalar Nu.atReturn k Strict.nuStart u) :
    k=12245 ∧ u.pc=0x430010 ∧ u.v[0]! = 0x3ea54461706c938b ∧ u.fpsr=16 := by
  obtain ⟨t,p⟩ := Nu.firstReturn
  obtain ⟨len,rfl⟩ := reflects nu_keep p run
  exact ⟨len,Nu.readback p⟩

theorem nu_enclosure {k u} (run : Execution RawAddWorkloads.scalar Nu.atReturn k Strict.nuStart u) :
    ∃ d, Arm.unpack64 u.v[0]! = some d ∧ d.real=RoundThirteen.center ∧
      |(d.real:ℝ)-FKS2Numerics.v1.nuAsympE30|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15<FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30<(633809324:ℝ)/10^15 := by
  obtain ⟨t,p⟩ := Nu.firstReturn
  obtain ⟨_,rfl⟩ := reflects nu_keep p run
  obtain ⟨d,decoded,err⟩ := Nu.return_error p
  have bits := (Nu.readback p).2.1
  have value : (Arm.unpack64 u.v[0]!).map Arm.Value.real=some RoundThirteen.center := by rw [bits]; decide +kernel
  rw [decoded] at value
  have center : d.real=RoundThirteen.center := Option.some.inj value
  have lo : (633809321:ℝ)/10^15<(RoundThirteen.center:ℝ)-1/10^15 := by norm_num [RoundThirteen.center]
  have hi : (RoundThirteen.center:ℝ)+1/10^15<(633809324:ℝ)/10^15 := by norm_num [RoundThirteen.center]
  refine ⟨d,decoded,center,err,?_⟩
  rw [center,abs_le] at err
  constructor <;> linarith

abbrev scalarStep (input : Bool × BitVec 128) := RawAddFFT.process input.1 input.2
private theorem fft_keep {s t} (_ : Process.valid FreshFP.Scalar.ops s)
    (step : Process.step FreshFP.Scalar.ops s=some t) (c : Bool × BitVec 128) : scalarStep c s=some t :=
  RawAddFFT.process_preserves c.1 c.2 step

theorem fft_first (policy : Nat → S → Bool × BitVec 128) :
    ∃ t, (drive scalarStep policy 0 10814 ScalarProcess.initial=some t ∧
      Execution scalarStep Process.atWrite 10814 ScalarProcess.initial t) ∧
      ∀ {k u}, Execution scalarStep Process.atWrite k ScalarProcess.initial u → k=10814 ∧ u=t := by
  obtain ⟨t,p⟩ := Process.firstWrite
  exact ⟨t,realizes fft_keep p policy 0,reflects fft_keep p⟩

theorem fft_readback {k u} (run : Execution scalarStep Process.atWrite k ScalarProcess.initial u) :
    k=10814 ∧ FFTError.Enclosed (ScalarProcess.coeffAt u u.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,p⟩ := Process.firstWrite
  obtain ⟨len,rfl⟩ := reflects fft_keep p run
  exact ⟨len,FFTError.processResult p⟩

end OriginalClosure.FirstReadback

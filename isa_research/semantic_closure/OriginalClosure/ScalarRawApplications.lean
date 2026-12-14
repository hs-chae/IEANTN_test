import OriginalClosure.ScalarRawSteps
import OriginalClosure.FPRawAudit
import OriginalClosure.VectorAgreement

namespace OriginalClosure.Scalar.Raw
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT

set_option maxRecDepth 131072
private theorem sizes : vectorLayout.im.text.size≤4*sourceTable.size ∧
    FreshFP.Scalar.layout.im.text.size≤4*FreshFP.Scalar.ops.size ∧
    ScalarProcess.harnessLayout.im.text.size≤4*ScalarProcess.executableHarness.val.size := by
  rw [checkedTable,FreshFP.Scalar.checkedTable]
  decide +kernel

theorem vector (choice : Bool) (seed : BitVec 128) :
    fft vectorLayout sourceTable choice seed=FFT.step vectorLayout sourceTable :=
  fft_eq fft_table sizes.1 Scalar.fft_bound Vector.vector_table choice seed

theorem scalar (choice : Bool) (seed : BitVec 128) :
    fft FreshFP.Scalar.layout FreshFP.Scalar.ops choice seed=FFT.step FreshFP.Scalar.layout FreshFP.Scalar.ops :=
  fft_eq scalar_table sizes.2.1 Scalar.scalar_bound Vector.scalar_table choice seed

theorem harness (choice : Bool) (seed : BitVec 128) :
    fft ScalarProcess.harnessLayout ScalarProcess.executableHarness.val choice seed=FFT.step ScalarProcess.harnessLayout ScalarProcess.executableHarness.val :=
  fft_eq harness_table sizes.2.2 Scalar.harness_bound Vector.harness_table choice seed

theorem nu_states (choice : Bool) (s : Strict.State) {op d n m}
    (pc : Nu.current strictNu FPControl.strictCode s=some (.bin op d n m)) :
    nu choice s = Strict.tick strictNu FPControl.strictCode s := by
  rw [nu_eq,FPControl.Raw.same]
  have index := pc
  unfold Nu.current at index
  have action (x : Bool) : Arm.updateFPSR s.fpsr x=s.fpsr ||| (if x then 16 else 0) := by
    cases x <;> simp [Arm.updateFPSR]
  by_cases al : s.pc.toNat%4=0 <;>
    simp [FPControl.nuStep,Scalar.nu_step_eq _ _ Scalar.nu_bound,Nu.step,Strict.tick,pc,index,al,
          operate_eq_reference,Arm.binary_source_agrees,RegisterSource.inexact_eq,action,FPControl.strictCode] at *

theorem fft_states {l code} (ok : audited fftTag l.im code=true) (size : l.im.text.size≤4*code.size)
    (old : bound (fftRow l.im) code=true) (vec : bound (Vector.row l.im) code=true)
    (s : S) (choice : Bool) (seed : BitVec 128) {op d n m}
    (pc : FFT.current l code s=some (.bin op d n m false)) :
    fft l code choice seed s=tickIn l code s := by
  rw [fft_eq ok size old vec]
  have index := pc
  unfold FFT.current at index
  have action (x : Bool) : Arm.updateFPSR (Arm.updateFPSR s.fpsr x) false=s.fpsr ||| (if x then 16 else 0) := by
    cases x <;> simp [Arm.updateFPSR]
  by_cases al : s.pc.toNat%4=0 <;>
    simp [FFT.step,tickIn,pc,index,al,operate_eq_reference,Arm.binary_source_agrees,
          RegisterSource.inexact_eq,action]

def process (seed : BitVec 128) (choice : Bool) (s : S) : Option S :=
  if s.pc≥ScalarProcess.startPC then fft ScalarProcess.harnessLayout ScalarProcess.executableHarness.val choice seed s
  else if s.pc≥ScalarProcess.base+0x44 then fft FreshFP.Scalar.layout FreshFP.Scalar.ops choice seed s
  else ScalarProcess.step FreshFP.Scalar.ops s

theorem process_eq (seed : BitVec 128) (choice : Bool) : process seed choice=Process.step FreshFP.Scalar.ops := by
  funext s
  simp [process,Process.step,harness,scalar]

theorem strict_return (choices : Nat → Strict.State → Bool) (start : Nat) :
    ∃ t, follow nu choices start 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center : ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 < (633809324:ℝ)/10^15 := by
  rw [show nu=FPControl.Raw.step from funext (fun b => funext (nu_eq b))]
  exact FPControl.Raw.scheduled_enclosure choices start

theorem polynomial (seed : BitVec 128) :
    ∃ t, EveryFirst (process seed) (Process.valid FreshFP.Scalar.ops) Process.atWrite 10814 ScalarProcess.initial t ∧
      FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path⟩ := Process.firstWrite
  exact ⟨t,all_choices (process_eq seed) path,FFTError.processResult path⟩

theorem vector_polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, Vector.schedule (fft vectorLayout sourceTable) inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  have equal : fft vectorLayout sourceTable=Vector.step vectorLayout sourceTable :=
    funext fun b => funext fun seed => (vector b seed).trans (Vector.vector_step b seed).symm
  rw [equal]
  exact Vector.polynomial inputs i

end OriginalClosure.Scalar.Raw

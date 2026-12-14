import OriginalClosure.VectorSteps
import OriginalClosure.VectorTables
import OriginalClosure.ScalarApplications

namespace OriginalClosure.Vector
open Arm64 FreshFP FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTApplication

set_option maxRecDepth 131072
private theorem sizes : vectorLayout.im.text.size ≤ 4*sourceTable.size ∧
    FreshFP.Scalar.layout.im.text.size ≤ 4*FreshFP.Scalar.ops.size ∧
    ScalarProcess.harnessLayout.im.text.size ≤ 4*ScalarProcess.executableHarness.val.size := by
  rw [FFTCore.checkedTable,FreshFP.Scalar.checkedTable]
  decide +kernel

theorem vector_step (choice : Bool) (seed : BitVec 128) :
    step vectorLayout sourceTable choice seed = FFT.step vectorLayout sourceTable :=
  step_eq vector_table Scalar.fft_bound sizes.1 choice seed

theorem scalar_step (choice : Bool) (seed : BitVec 128) :
    step FreshFP.Scalar.layout FreshFP.Scalar.ops choice seed = FFT.step FreshFP.Scalar.layout FreshFP.Scalar.ops :=
  step_eq scalar_table Scalar.scalar_bound sizes.2.1 choice seed

theorem harness_step (choice : Bool) (seed : BitVec 128) :
    step ScalarProcess.harnessLayout ScalarProcess.executableHarness.val choice seed =
      FFT.step ScalarProcess.harnessLayout ScalarProcess.executableHarness.val :=
  step_eq harness_table Scalar.harness_bound sizes.2.2 choice seed

/-- Each instruction may independently choose its inactive upper-vector policy and
    arbitrary initial bits for the ASL uninitialized result. -/
def schedule (f : Bool → BitVec 128 → S → Option S) (inputs : Nat → S → Bool × BitVec 128) :
    Nat → Nat → S → Option S
  | _,0,s => some s
  | i,k+1,s =>
    let (choice,seed) := inputs i s
    (f choice seed s).bind (schedule f inputs (i+1) k)

private theorem along {f : Bool → BitVec 128 → S → Option S} {g : S → Option S} {valid : S → Prop}
    (agrees : ∀ choice seed, f choice seed=g) {k s t} (p : Path g valid k s t)
    (inputs : Nat → S → Bool × BitVec 128) (i : Nat) : schedule f inputs i k s=some t := by
  induction p generalizing i with
  | stop => rfl
  | next _ action _ ih => simp [schedule,agrees,action,ih]

theorem returned {choice seed t}
    (p : Path (step vectorLayout sourceTable choice seed) (FFT.valid vectorLayout sourceTable) 4959 concreteEntry t) :
    FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal :=
  FFTError.vectorResult (vector_step choice seed ▸ p)

theorem polynomial (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    ∃ t, schedule (step vectorLayout sourceTable) inputs i 4959 concreteEntry=some t ∧
      t.pc=0x210c1c ∧ t.fpsr=16 ∧ FFTError.Enclosed (coeff t) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path,pc,status,_⟩ := FFT.vectorBody
  have physical := (vector_step false 0).symm ▸ path
  exact ⟨t,along vector_step path inputs i,pc,status,returned physical⟩

def native (p : CpuProgram Unit Unit) (choice : Bool) (seed : BitVec 128) (s : S) : Option S :=
  if s.pc=FFTMask.site then fetchedStep p FFTNativeSuffix.start s else step vectorLayout sourceTable choice seed s

theorem native_agrees (p : CpuProgram Unit Unit) (choice : Bool) (seed : BitVec 128) :
    native p choice seed=fetchedStep p FFTNativeSuffix.start := by
  funext s
  by_cases guardPC : s.pc=FFTMask.site
  · simp [native,guardPC]
  · simp [native,fetchedStep,guardPC,vector_step]

theorem native_polynomial (p : CpuProgram Unit Unit) (inputs : Nat → S → Bool × BitVec 128) (i : Nat) :
    schedule (native p) inputs i 4955 concreteEntry=some guardEntry ∧
    FFTNativeSuffix.Chain p 5 (FFTNativeSuffix.embed guardEntry) FFTNativeSuffix.finish ∧
    FFTNativeSuffix.finish.pc=0x210c28#64 ∧ FFTNativeSuffix.finish.fpsr=16#32 ∧
    FFTError.Enclosed (FFTNativeSuffix.coeff FFTNativeSuffix.finish) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨prefixPath,chain,pc,flags,enclosed,cert⟩ := FFTNativeSuffix.result p
  exact ⟨along (native_agrees p) prefixPath inputs i,chain,pc,flags,enclosed,cert⟩

end OriginalClosure.Vector

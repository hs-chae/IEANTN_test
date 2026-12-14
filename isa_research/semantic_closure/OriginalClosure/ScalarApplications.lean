import OriginalClosure.ScalarWorkload
import OriginalClosure.FFTNativeSuffix

namespace OriginalClosure.Scalar
open Arm64 FreshFP FFTCore SemanticFP FFTWPoly ZeroFreeFFT
open OriginalClosure.FFTApplication

/-- At every reached state either architectural choice is available. All
    successors at a live state coincide and every path first hits the endpoint. -/
inductive EveryFirst {σ : Type} (f : Bool → σ → Option σ) (valid stop : σ → Prop) :
    Nat → σ → σ → Prop where
  | hit (s) : stop s → EveryFirst f valid stop 0 s s
  | next {s u t k} : ¬stop s → valid s → (∀ choice, f choice s=some u) →
      EveryFirst f valid stop k u t → EveryFirst f valid stop (k+1) s t

theorem all_choices {σ : Type} {f : Bool → σ → Option σ} {old : σ → Option σ}
    {valid stop : σ → Prop} (same : ∀ choice, f choice=old) {s t n} (h : First old valid stop n s t) :
    EveryFirst f valid stop n s t := by
  induction h with
  | hit s h => exact .hit s h
  | next live ok st tail ih => exact .next live ok (fun b => same b ▸ st) ih

def follow {σ : Type} (f : Bool → σ → Option σ) (choices : Nat → σ → Bool) :
    Nat → Nat → σ → Option σ
  | _,0,s => some s
  | i,k+1,s => (f (choices i s) s).bind (follow f choices (i+1) k)

theorem every_schedule_returns {σ : Type} {f : Bool → σ → Option σ} {valid stop : σ → Prop}
    {s t n} (h : EveryFirst f valid stop n s t) (choices : Nat → σ → Bool) (i : Nat) :
    follow f choices i n s=some t := by
  induction h generalizing i with
  | hit => rfl
  | next _ _ st _ ih => simp [follow,st,ih]

theorem nu_bound_from_execution :
    ∃ t, EveryFirst (nuStep FreshFP.strictNu (Strict.table FreshFP.strictNu)) Nu.nuValid Nu.atReturn
      12245 Strict.nuStart t ∧ t.fpsr=16 ∧
      (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15) ∧
      (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 ≤ (6339:ℝ)/10^10 := by
  obtain ⟨t,path,status,accuracy⟩ := nu_first false
  have native : First Nu.nuStep Nu.nuValid Nu.atReturn 12245 Strict.nuStart t :=
    by simpa only [nu_step_eq _ _ nu_bound,Nu.nuStep] using path
  exact ⟨t,all_choices (nu_step_eq _ _ nu_bound) native,status,accuracy,Nu.returned_thresholds native⟩

theorem polynomial_from_execution :
    ∃ t, EveryFirst processStep (Process.valid FreshFP.Scalar.ops) Process.atWrite 10814 ScalarProcess.initial t ∧
      FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨t,path,err⟩ := fft_first false
  have native := process_step_eq false ▸ path
  have result := Process.writeArgumentsAtFirst native
  exact ⟨t,all_choices process_step_eq native,err,FFTError.polynomial _ result.2.2.2.2.2.2.2.1 err⟩

def nativeStep (p : CpuProgram Unit Unit) (choice : Bool) (s : S) : Option S :=
  if s.pc=FFTMask.site then fetchedStep p FFTNativeSuffix.start s
  else fftStep vectorLayout sourceTable choice s

theorem native_agrees (p : CpuProgram Unit Unit) (choice : Bool) :
    nativeStep p choice=fetchedStep p FFTNativeSuffix.start := by
  funext s
  by_cases h : s.pc=FFTMask.site
  · simp [nativeStep,h]
  · simp [nativeStep,fetchedStep,h,fft_step_eq _ _ fft_bound]

theorem native_polynomial (p : CpuProgram Unit Unit) (choice : Bool) :
    Path (nativeStep p choice) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry ∧
    FFTNativeSuffix.Chain p 5 (FFTNativeSuffix.embed guardEntry) FFTNativeSuffix.finish ∧
    FFTError.Enclosed (FFTNativeSuffix.coeff FFTNativeSuffix.finish) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨prefixPath,chain,_,_,err,math⟩ := FFTNativeSuffix.result p
  exact ⟨native_agrees p choice ▸ prefixPath,chain,err,math⟩

end OriginalClosure.Scalar

import OriginalClosure.ScalarTables
import OriginalClosure.ScalarSteps
import SemanticFP.NuError
import SemanticFP.FFTError

namespace OriginalClosure.Scalar
open SemanticFP SemanticFP.Arm FreshFP Float64

def processStep (choice : Bool) (s : FFTCore.S) :=
  if s.pc >= ScalarProcess.startPC then fftStep ScalarProcess.harnessLayout ScalarProcess.executableHarness.val choice s
  else if s.pc >= ScalarProcess.base+0x44 then fftStep FreshFP.Scalar.layout FreshFP.Scalar.ops choice s
  else ScalarProcess.step FreshFP.Scalar.ops s

theorem process_step_eq (choice : Bool) : processStep choice=Process.step FreshFP.Scalar.ops := by
  funext s
  simp [processStep,Process.step,fft_step_eq _ _ harness_bound,fft_step_eq _ _ scalar_bound]

theorem nu_first (choice : Bool) : ∃ t, First (nuStep FreshFP.strictNu (Strict.table FreshFP.strictNu) choice)
    Nu.nuValid Nu.atReturn 12245 Strict.nuStart t ∧ t.fpsr=16 ∧ ∃ d, unpack64 t.v[0]! = some d ∧
    |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30| ≤ (1:ℝ)/10^15 := by
  rw [nu_step_eq _ _ nu_bound]
  exact Nu.strictNuError

theorem fft_first (choice : Bool) : ∃ t, First (processStep choice) (Process.valid FreshFP.Scalar.ops)
    Process.atWrite 10814 ScalarProcess.initial t ∧ FFTError.Enclosed (ScalarProcess.coeffAt t t.x[1]!) := by
  rw [process_step_eq]
  obtain ⟨t,first⟩ := Process.firstWrite
  exact ⟨t,first,(FFTError.processResult first).1⟩

theorem vector_return (choice : Bool) : ∃ t, Path (fftStep FFTCore.vectorLayout FFTCore.sourceTable choice)
    (FFT.valid FFTCore.vectorLayout FFTCore.sourceTable) 4959 FFTCore.concreteEntry t ∧
    FFTError.Enclosed (FFTCore.coeff t) := by
  rw [fft_step_eq _ _ fft_bound]
  obtain ⟨t,path,_⟩ := FFT.vectorBody
  exact ⟨t,path,(FFTError.vectorResult path).1⟩

end OriginalClosure.Scalar

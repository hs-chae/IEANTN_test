import SemanticFP.FFTSteps
import SemanticFP.NuSteps
import FreshFP.ScalarComplete
import FreshFP.FFTComplete
import ScalarProcess.Result

namespace SemanticFP
open FreshFP FFTCore

theorem Path.deterministic {S : Type} {step : S → Option S} {valid : S → Prop}
    {n : ℕ} {s a b : S} (one : Path step valid n s a) (two : Path step valid n s b) : a = b := by
  induction one with
  | stop => cases two; rfl
  | next ok eq tail ih =>
    cases two with
    | next _ eq' tail' =>
      rw [eq] at eq'
      cases eq'
      exact ih tail'

namespace FFT

theorem vectorBody :
    ∃ t, Path (step vectorLayout sourceTable) (valid vectorLayout sourceTable)
      4959 concreteEntry t ∧ t.pc = 0x210c1c ∧ t.fpsr = 16 ∧
      (List.range 17).mapM (coeff t) = some fftwExpected.toList :=
  ⟨_,path_of_trace strictFFTBody, strictFFTValues⟩

theorem scalarBody :
    ∃ t, Path (step Scalar.layout Scalar.ops) (valid Scalar.layout Scalar.ops)
      5395 Scalar.start t ∧ t.pc = Scalar.returnTo ∧ t.fpsr = 16 ∧
      (List.range 17).mapM (Scalar.readWord t) = some fftwExpected.toList :=
  ⟨_,path_of_trace Scalar.scalarTrace, Scalar.scalarCoefficients⟩

end FFT

namespace Process
open ScalarProcess

/-- The fixed accessor consists entirely of integer, branch and memory operations.
The same table is used by the frozen first-write theorem. -/
private theorem accessor_nonarith (i : ℕ) (d n m : ℕ) (op : Float64.BinOp) (both : Bool) :
    executableAccessor.val[i]?.join ≠ some (.bin op d n m both) := by
  by_cases hi : i < 17
  · interval_cases i <;> simp [executableAccessor]
  · have size : executableAccessor.val.size = 17 := by decide
    rw [Array.getElem?_eq_none (by omega)]
    simp

def step (body : Array (Option Instr)) (s : S) : Option S :=
  if s.pc >= startPC then FFT.step harnessLayout executableHarness.val s
  else if s.pc >= base+0x44 then FFT.step Scalar.layout body s
  else ScalarProcess.step body s

def valid (body : Array (Option Instr)) (s : S) : Prop :=
  if s.pc >= startPC then FFT.valid harnessLayout executableHarness.val s
  else if s.pc >= base+0x44 then FFT.valid Scalar.layout body s
  else FFT.valid Scalar.layout executableAccessor.val s

theorem step_correct (body : Array (Option Instr)) (s t : S)
    (h : ScalarProcess.step body s = some t) : valid body s ∧ step body s = some t := by
  by_cases harness : s.pc >= startPC
  · simpa [step,valid,harness] using FFT.step_correct _ _ s t
      (by simpa [ScalarProcess.step,harness] using h :
        tickIn harnessLayout executableHarness.val s = some t)
  by_cases core : s.pc >= base+0x44
  · simpa [step,valid,harness,core] using FFT.step_correct _ _ s t
      (by simpa [ScalarProcess.step,harness,core] using h :
        tickIn Scalar.layout body s = some t)
  refine ⟨?_,by simpa [step,harness,core] using h⟩
  simp only [valid,harness,core,ite_false,FFT.valid,FFT.formatValid,FFT.roundingValid,FFT.current]
  cases v : executableAccessor.val[(s.pc-Scalar.layout.im.textBase).toNat/4]?.join with
  | none => trivial
  | some ins =>
    cases ins <;> try trivial
    case bin op d n m both => exact (accessor_nonarith _ d n m op both v).elim

theorem run_eq (code : Array (Option Instr)) (n : ℕ) (s : S) :
    run (ScalarProcess.step code) n s = ScalarProcess.trace code n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run,ScalarProcess.trace]
    cases ScalarProcess.step code s <;> simp [ih]

theorem firstWritePath :
    ∃ t, Path (step Scalar.ops) (valid Scalar.ops) 10814 initial t ∧ writeContract t :=
  ⟨_,checkedPath (step_correct _) ((run_eq ..).trans processTrace),writeArguments⟩

theorem readback_of_path {t : S}
    (h : Path (step Scalar.ops) (valid Scalar.ops) 10814 initial t) :
    writeContract t := by
  obtain ⟨u,p,hu⟩ := firstWritePath
  exact h.deterministic p ▸ hu

end Process
end SemanticFP

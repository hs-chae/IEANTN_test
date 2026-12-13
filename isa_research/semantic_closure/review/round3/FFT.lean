import OriginalClosure.FFTTerminal
import FetchedMemory

namespace RoundThree
open Arm64 OriginalClosure.FFTApplication OriginalClosure.FFTMask
open FreshFP FreshFP.FFTCore SemanticFP FFTWPoly ZeroFreeFFT

private def halted : CpuState Unit Unit := { os := (), status := .Halted }

/-- At the guard actually reached in the 4,960-step run, the mixed semantics
    executes the mask for a halted seed. There is no original Step from its
    native input in any original program. -/
theorem mixed_visit_without_original_step :
    Path (mixedStep halted) (FFT.valid vectorLayout sourceTable) 4955 concreteEntry guardEntry ∧
    (∃ t, mixedStep halted guardEntry = some t) ∧
    (∀ (p : CpuProgram Unit Unit) t, ¬ Step p (nativeInput halted guardEntry) t) := by
  refine ⟨reaches_guard halted,?_,?_⟩
  · unfold mixedStep
    rw [ite_eq_left at_guard.1]
    have fetch : imageWord guardEntry.pc = some raw := at_guard.1 ▸ text_at_guard
    rw [fetch]
    simp [native_decode]
  · intro p t h
    cases h <;> contradiction

theorem coefficients_independent_of_post_pc (pc : UInt64) :
    FFTError.Enclosed (coeff {finalFFT with pc := pc}) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨_,_,h⟩ := checked_guard_and_result halted
  exact h

#print axioms mixed_visit_without_original_step
#print axioms coefficients_independent_of_post_pc
end RoundThree

import OriginalClosure.VectorFirstCertificate

namespace OriginalClosure.VectorFirst
open FreshFP SemanticFP FFTCore FFTWPoly ZeroFreeFFT
open OriginalClosure.FirstReadback (Execution drive reflects realizes)

abbrev step (choice : Bool × BitVec 128) := RawAddFFT.vector choice.1 choice.2

private theorem keep {s t} (_ : FFT.valid vectorLayout sourceTable s)
    (edge : FFT.step vectorLayout sourceTable s=some t) (c : Bool × BitVec 128) : step c s=some t :=
  RawAddFFT.vector_preserves c.1 c.2 edge

/-- Every architectural choice schedule reaches the same first observation. -/
theorem scheduled (policy : Nat → S → Bool × BitVec 128) (i : Nat) :
    drive step policy i 4959 concreteEntry=some finalFFT ∧ Execution step boundary 4959 concreteEntry finalFFT :=
  realizes keep source_first policy i

/-- A competing first hit supplies only its raw steps, choices and stop predicate. -/
theorem readback {k u} (run : Execution step boundary k concreteEntry u) :
    k=4959 ∧ u=finalFFT ∧ u.pc=0x210c1c ∧ u.fpsr=16 ∧
    (List.range 17).mapM (coeff u)=some fftwExpected.toList ∧
    FFTError.Enclosed (coeff u) ∧ PolynomialCertificate 16 canonicalReal := by
  obtain ⟨length,rfl⟩ := reflects keep source_first run
  exact ⟨length,rfl,strictFFTValues.1,strictFFTValues.2.1,strictFFTValues.2.2,FFTError.vectorResult source_first.path⟩

set_option maxRecDepth 131072
set_option maxHeartbeats 1800000

/-- The observed instruction is a live conditional branch. Its successor is
    outside the measured region and is independent of the FADD choices. -/
theorem continues (choice : Bool × BitVec 128) :
    step choice finalFFT=some {finalFFT with pc:=0x210c28} := by
  have edge : tick fftOps finalFFT=some {finalFFT with pc:=0x210c28} := by rfl
  have source := (FFT.step_correct vectorLayout fftOps _ _ edge).2
  apply RawAddFFT.vector_preserves choice.1 choice.2
  rwa [checkedTable]

end OriginalClosure.VectorFirst

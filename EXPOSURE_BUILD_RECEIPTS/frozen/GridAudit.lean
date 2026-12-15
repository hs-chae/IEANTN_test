import ScopedNumerical.GridChunks.Fact0Row1.Chunk0000
import ScopedNumerical.Checkers
import ScopedNumerical.PrimitiveChunks

#print axioms ScopedNumerical.PrimitiveTranscript.checkChunk_sound
#print axioms ScopedNumerical.Dag.checkUpper_correct
#print axioms ScopedNumerical.GridChunks.Fact0Row1.Chunk0000.checked
#check ScopedNumerical.GridChunks.Fact0Row1.Chunk0000.checked

open LeanCert.Core LeanCert.Engine ScopedNumerical
namespace ExposureReplay

/-- A single regenerated row segment, with the original precision and inclusive indices. -/
theorem first_segment :
    ∑ k ∈ Finset.Icc 0 31, Expr.eval (sumBodyRealEnv k)
      (ScopedNumerical.Input.decode InputData.Fact0Row1.nodes) ≤
      (↑(mkRat 1415799442736700 (2 ^ 100)) : ℝ) := by
  refine CH2QRH.DensityComputation.verify_upper _ 0 31 _
    InputData.Fact0Row1.cfg (by decide) ?_
  rw [← ScopedNumerical.Dag.checkUpper_correct]
  exact GridChunks.Fact0Row1.Chunk0000.checked

#print axioms first_segment
end ExposureReplay

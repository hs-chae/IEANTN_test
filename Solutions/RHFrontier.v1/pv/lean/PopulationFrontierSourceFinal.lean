/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTCertificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real MeasureTheory
namespace RHFrontier.PopulationFFT.SourceFinal
open RH080Next.FFTPV RH080Next.FFT RH080Next.FFT.IntegerModel RH080Next.Explicit

/-- Exact changed C answer: three-limb conversion, complete N17 trace,
original directed divisions and the justified100ulp allowance. -/
theorem norm_answer_checked :
    Full.RH080Next.FFTPV.MainSuffix.normAnswer .fap Certificate.accepted =
      1681334247971481155 := by
  change Postprocess.finishValue true 131072
    (NormalizeSource.totalValue true
      (RH080Next.FFT.Limbs.ceilQuotient (absSum Certificate.accepted.output)
        (1000000000^2)) 131072)
    (100*PopulationForest17.quad)=1681334247971481155
  rw [Certificate.accepted_sum,PopulationForest17.quad_checked]
  norm_num [Postprocess.finishValue,Postprocess.scalarConvert,Postprocess.profileAllowance,
    NormalizeSource.totalValue,NormalizeSource.quadValue,
    RH080Next.FFT.Limbs.ceilQuotient,AnswerSource.computed,AnswerSource.limit,AnswerSource.sentinel]

/-- Complete actual source/main correspondence and modeled numerical call.
Compiled stdout association uses the documented generic toolchain/OS contract. -/
theorem actual_source_result :
    Full.RH080Next.FFTPV.SourceOutput.Result .fap 1681334247971481155 := by
  have actual := Full.RH080Next.FFTPV.SourceOutput.actual_result .fap Certificate.accepted
    (by rw [norm_answer_checked]; norm_num [AnswerSource.sentinel])
  simpa only [norm_answer_checked] using actual

/-- Every non-sentinel modeled output of the changed source gives the real
periodic norm enclosure. The actual entire source call determines the word. -/
theorem source_output_periodic_norm (out : Nat)
    (actual : Full.RH080Next.FFTPV.SourceOutput.Result .fap out) :
    (∫ y in (0:ℝ)..1, |nodalPolynomial RHFrontier.Population.Data.affineNodes y|) ≤
      (out:ℝ)/1000000000000000000 := by
  have value := (Full.RH080Next.FFTPV.SourceOutput.result_value_eq
    Certificate.accepted actual).trans norm_answer_checked
  rw [value]
  exact RHFrontier.Population.FFTMath.kernel_periodic_norm

theorem source_first_actual_norm (hBRNorm : SourceBRFourierNormFive) :
    (∫ u : ℝ, |inverseCosine
      (affineSpectrum RHFrontier.Population.Data.affineNodes 80) u|) ≤
      (1681335/1000000:ℝ) := by
  rw [hBRNorm RHFrontier.Population.Data.affineNodes 80 (by norm_num)
    (by rw [RHFrontier.Population.affineNodes_length]) RHFrontier.Population.terminal_zero]
  exact (source_output_periodic_norm _ actual_source_result).trans (by norm_num)

#print axioms norm_answer_checked
#print axioms actual_source_result
#print axioms source_output_periodic_norm
#print axioms source_first_actual_norm
end RHFrontier.PopulationFFT.SourceFinal

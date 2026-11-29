/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationConvert3SourceBase
import FFTMainFinishBase
set_option autoImplicit false
namespace RHFrontier.PopulationFFT.Postprocess
open RH080Next.FFTPV

/-- Both newly versioned source profiles use the proved 100ulp allowance.
Their grids, coefficient scaling and normalization routines remain distinct. -/
def profileAllowance (_ : Bool) : Nat := 100

def scalarConvert (m : Nat) : Nat :=
  if m < 2^64 then m else AnswerSource.sentinel

def answerResult (data : Nat → Nat) (allowance : Nat) : Nat :=
  AnswerSource.computed (Source3.result data 192) (Source3.result data 208)
    AnswerSource.sentinel allowance

def finishValue (fap : Bool) (n total quad : Nat) : Nat :=
  AnswerSource.computed (scalarConvert total)
    (scalarConvert (NormalizeSource.quadValue quad n))
    AnswerSource.sentinel (profileAllowance fap)

theorem answer_result_eq (data : Nat → Nat) (fap : Bool)
    (totalDigits : ∀ k, k < 6 → data (192+k) < 1000000000)
    (quadDigits : ∀ k, k < 6 → data (208+k) < 1000000000) :
    answerResult data (profileAllowance fap) =
      AnswerSource.computed (scalarConvert (MainFinish.magnitudeAt data 192))
        (scalarConvert (MainFinish.magnitudeAt data 208))
        AnswerSource.sentinel (profileAllowance fap) :=
  congrArg₂ (fun a b => AnswerSource.computed a b AnswerSource.sentinel (profileAllowance fap))
    (Source3.converted_magnitude data 192 totalDigits)
    (Source3.converted_magnitude data 208 quadDigits)

theorem finishValue_fits (fap : Bool) (n total quad : Nat) :
    finishValue fap n total quad < 2^64 :=
  AnswerSource.computed_fits _ _ _ _ (of_decide_eq_true rfl) (of_decide_eq_true rfl)

#print axioms answer_result_eq
#print axioms finishValue_fits
end RHFrontier.PopulationFFT.Postprocess

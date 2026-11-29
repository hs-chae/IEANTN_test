/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTTemplate
import PopulationFFTPostprocess
import PopulationInputSource
import PopulationConvert3Source
import W4Convert3RecursiveSource
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option debug.skipKernelTC false
namespace RHFrontier.PopulationFFT.FullTransport
open Lean RHFrontier.CheckedReinstantiation

private def replacePrefix (old fresh : Name) : Name → Name
  | .anonymous => .anonymous
  | n@(.str p s) => if n == old then fresh else .str (replacePrefix old fresh p) s
  | n@(.num p i) => if n == old then fresh else .num (replacePrefix old fresh p) i

private def sameAST (env : Environment) (old fresh : Name) : Bool :=
  if !old.toString.endsWith "_ast" then false else
    match env.find? old, env.find? fresh with
    | some (.defnInfo a), some (.defnInfo b) => a.value == b.value
    | _, _ => false

def seeds : CoreM Renaming := do
  let env ← getEnv
  let base ← Transport.sourceDataSeeds
  -- Identical helper bodies keep their original generic execution proofs.
  -- Changed source bytes, programs, input selector, converter and main remain
  -- explicit replacements. Structural equality here is only a reuse heuristic;
  -- every resulting declaration still passes the kernel's type checker.
  let mut result := NameMap.filter (fun old fresh => !sameAST env old fresh) base
  for (old, _) in env.constants do
    if Name.isPrefixOf `RH080Next.FFTRecursivePV old then
      let fresh := replacePrefix `RH080Next.FFTRecursivePV `RHFrontier.W4Convert3RecursivePV old
      if env.contains fresh && !sameAST env old fresh then result := result.insert old fresh
  let extra := #[
    (`RH080Next.FFTPV.convert_bound_ast, `RHFrontier.PopulationFFT3RecursivePV.convert_bound_ast),
    (`RH080Next.FFTPV.ConvertBoundSource.result, `RHFrontier.PopulationFFT.Source3.result),
    (`RH080Next.FFTPV.ConvertBoundSource.result_fits, `RHFrontier.PopulationFFT.Source3.result_fits),
    (`RH080Next.FFTPV.ConvertBoundSource.converted_magnitude, `RHFrontier.PopulationFFT.Source3.converted_magnitude),
    (`RH080Next.FFTPV.ConvertBoundSource.Correct, `RHFrontier.PopulationFFT.Source3.Correct),
    (`RH080Next.FFTPV.ConvertBoundSource.convert_bound_total, `RHFrontier.PopulationFFT.Source3.convert_bound_total),
    (`RH080Next.FFTPV.AnswerSource.profileAllowance, `RHFrontier.PopulationFFT.Postprocess.profileAllowance),
    (`RH080Next.FFTPV.AnswerSource.result, `RHFrontier.PopulationFFT.Postprocess.answerResult),
    (`RH080Next.FFTPV.MainFinish.scalarConvert, `RHFrontier.PopulationFFT.Postprocess.scalarConvert),
    (`RH080Next.FFTPV.MainFinish.finishValue, `RHFrontier.PopulationFFT.Postprocess.finishValue),
    (`RH080Next.FFTPV.MainFinish.finishValue_fits, `RHFrontier.PopulationFFT.Postprocess.finishValue_fits),
    (`RH080Next.FFTPV.MainFinish.answer_result_eq, `RHFrontier.PopulationFFT.Postprocess.answer_result_eq),
    (`RH080Next.FFTPV.EncodedSelector.fap_encoded_node_correct,
      `RHFrontier.PopulationFFT.InputSource.actual_encoded_node_correct)]
  for (old, fresh) in extra do
    unless env.contains old && env.contains fresh do
      throwError "Missing exact new source contract {old} -> {fresh}"
    result := result.insert old fresh
  return result

end RHFrontier.PopulationFFT.FullTransport


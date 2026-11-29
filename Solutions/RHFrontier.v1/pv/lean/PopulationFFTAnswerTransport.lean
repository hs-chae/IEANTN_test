/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTTransportConfig
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command RHFrontier.CheckedReinstantiation
run_cmd do
  let replacements ← liftCoreM RHFrontier.PopulationFFT.FullTransport.seeds
  let root ← liftCoreM <| instantiate RHFrontier.PopulationFFT.Transport.eligible
    `RHFrontier.PopulationFFT.Answer `RH080Next.FFTPV.AnswerSource.answer_total replacements
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
    throwError "Forbidden axiom in new converter/answer source program: {axioms}"
  logInfo m!"POPULATION_ACTUAL_ANSWER_TOTAL_KERNEL_CHECKED {root}: {axioms}"

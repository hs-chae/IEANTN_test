/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTAnswerSource
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Lean Elab Command RHFrontier.CheckedReinstantiation
run_cmd do
  let replacements ← liftCoreM RHFrontier.PopulationFFT.FullTransport.seeds
  let replacements := replacements.insert
    `RH080Next.FFTPV.AnswerSource.source_answer_total
    `RHFrontier.PopulationFFT.AnswerSourceBridge.source_answer_total
  let root ← liftCoreM <| instantiate
    (fun n => RHFrontier.PopulationFFT.Transport.eligible n ||
      Name.isPrefixOf `RHFrontier.PopulationFFT.Template n)
    `RHFrontier.PopulationFFT.Full `RHFrontier.PopulationFFT.Template.source_bundle replacements
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
    throwError "Unverified axiom in changed-source whole program {root}: {axioms}"
  logInfo m!"POPULATION_WHOLE_SOURCE_BUNDLE_KERNEL_CHECKED {root}: {axioms}"

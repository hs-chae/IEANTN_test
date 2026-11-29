/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CheckedReinstantiation
import FFTMainSourceNormProgram
import PopulationFFT3RecursiveSource
import PopulationInputFacts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option debug.skipKernelTC false
namespace RHFrontier.PopulationFFT.Transport
open Lean RHFrontier.CheckedReinstantiation

private def replacePrefix (old fresh : Name) : Name → Name
  | .anonymous => .anonymous
  | n@(.str p s) => if n == old then fresh else .str (replacePrefix old fresh p) s
  | n@(.num p i) => if n == old then fresh else .num (replacePrefix old fresh p) i

/-- Names of already checked source/data facts. These are not assumed results:
every use is checked against its actual type by the kernel. The old numerical
FFT output or old norm bound is deliberately absent from this replacement map. -/
def sourceDataSeeds : CoreM Renaming := do
  let env ← getEnv
  let mut seeds : Renaming := {}
  let pairs := #[
    (`RH080Next.FapPV.Data.scale, `RHFrontier.Population.Data.scale),
    (`RH080Next.FapPV.Data.mesh, `RHFrontier.Population.Data.mesh),
    (`RH080Next.FapPV.Data.encoded, `RHFrontier.Population.Data.encoded),
    (`RH080Next.FapPV.Data.encodedNode, `RHFrontier.Population.Data.encodedNode),
    (`RH080Next.FapPV.Data.integerNode, `RHFrontier.Population.Data.integerNode),
    (`RH080Next.FapPV.Data.rationalNode, `RHFrontier.Population.Data.rationalNode),
    (`RH080Next.FapPV.Data.nodes, `RHFrontier.Population.Data.nodes),
    (`RH080Next.FapPV.Data.encoded_length, `RHFrontier.PopulationFFT.InputFacts.encoded_length),
    (`RH080Next.FapPV.Data.encoded_all_fit, `RHFrontier.PopulationFFT.InputFacts.encoded_all_fit),
    (`RH080Next.FapPV.Data.encoded_fit, `RHFrontier.PopulationFFT.InputFacts.encoded_fit)]
  for (old, fresh) in pairs do
    unless env.contains old && env.contains fresh do
      throwError "Missing exact source/data replacement {old} -> {fresh}"
    seeds := seeds.insert old fresh
  for (old, _) in env.constants do
    if Name.isPrefixOf `RH080Next.FapFFTRecursivePV old then
      let fresh := if old == `RH080Next.FapFFTRecursivePV.fap_recursive_norm_upper_ast then
        `RHFrontier.PopulationFFT3RecursivePV.population_recursive_norm_upper_ast else
        replacePrefix `RH080Next.FapFFTRecursivePV `RHFrontier.PopulationFFT3RecursivePV old
      if env.contains fresh then seeds := seeds.insert old fresh
  return seeds

def eligible (name : Name) : Bool :=
  Name.isPrefixOf `RH080Next name || name.toString.startsWith "_private.FFT" ||
    name.toString.startsWith "_private.ExplicitFFT"

end RHFrontier.PopulationFFT.Transport

open Lean Elab Command RHFrontier.CheckedReinstantiation
run_cmd do
  let seeds ← liftCoreM RHFrontier.PopulationFFT.Transport.sourceDataSeeds
  for root in [`RH080Next.FFTPV.EncodedSelector.fap_encoded_node_correct,
      `RH080Next.FFTPV.InputLoader.Profile.encoded_bound] do
    let fresh ← liftCoreM <| instantiate RHFrontier.PopulationFFT.Transport.eligible
      `RHFrontier.PopulationFFT.Reinstantiated root seeds
    let axioms ← collectAxioms fresh
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Forbidden axiom in transported source fact {fresh}: {axioms}"
    logInfo m!"POPULATION_TYPED_SOURCE_STAGE {fresh}: {axioms}"

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationFFTTransport
set_option autoImplicit false
namespace RHFrontier.PopulationFFT.InputSource
open GoldbachDirect GoldbachDirect.Semantics

/-- Universal typed correctness of the actual new C input selector, including
its range guard, every selected branch, literal return and caller frame. The
complete FFT/norm source call remains a separate theorem. -/
theorem actual_encoded_node_correct {F : Type} (context : Context F)
    (pinned : context.program = RHFrontier.PopulationFFT3RecursivePV.program)
    (before : State F) (j : Nat) (well : GoldbachDirect.SourceLocals.WellScoped before) (fits : j < 2^64) :
    Correspondence.SourceSyntaxCorresponds RHFrontier.PopulationFFT3RecursivePV.source
        RHFrontier.PopulationFFT3RecursivePV.program ∧
      RH080Next.FFTPV.EncodedSelector.Correct context before j
        (RHFrontier.Population.Data.encodedNode j) :=
  RHFrontier.PopulationFFT.Reinstantiated.RH080Next.FFTPV.EncodedSelector.fap_encoded_node_correct
    context pinned before j well fits

#print axioms actual_encoded_node_correct
end RHFrontier.PopulationFFT.InputSource

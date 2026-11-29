/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FFTSourceOutput
set_option autoImplicit false
namespace RHFrontier.PopulationFFT.Template
open RH080Next.FFTPV

/-- This is a template over the ORIGINAL two-profile API, not a theorem about
the changed population program. It packages constructive actual source/main
execution and universal numerical correctness so the untrusted proposer can
reinstantiate their shared dependency cone in one kernel-checked operation. -/
theorem source_bundle (p : InputLoader.Profile) (certificate : MainCertificate.Certificate p)
    (nonSentinel : MainSuffix.normAnswer p certificate ≠ AnswerSource.sentinel) :
    SourceOutput.Result p (MainSuffix.normAnswer p certificate) ∧
      ∀ out, SourceOutput.Result p out → out = MainSuffix.normAnswer p certificate :=
  ⟨SourceOutput.actual_result p certificate nonSentinel,
    fun _ actual => SourceOutput.result_value_eq certificate actual⟩

#print axioms source_bundle
end RHFrontier.PopulationFFT.Template

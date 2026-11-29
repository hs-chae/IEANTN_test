/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.AffineFourierWindow
import IEANTN.Nodes.FapFourierNorm.v2.Tables

noncomputable section
open Real MeasureTheory IEANTN.AffineFourierWindow
namespace FapSignedLogMoment.v2

/-- Signed logarithmic moment of the original Fap400/m80 window. The proof
couples the original source-first C total norm with the actual C moment outputs,
an all-real quartic cosine remainder, exact dilation and signed-integral bounds. This is an original derived
bound; it is not attributed as a statement of the BR paper. -/
def signed_log_cap : Prop :=
  (∫ u : ℝ, |inverseCosine (affineSpectrum FapFourierNorm.v2.Tables.affineNodes 80) u| *
    log |u|) ≤ -(241 / 200 : ℝ)

end FapSignedLogMoment.v2

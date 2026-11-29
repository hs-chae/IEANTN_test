/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.AffineFourierWindow
import IEANTN.Nodes.FapFourierNorm.v2.Tables

noncomputable section
open Real MeasureTheory IEANTN.AffineFourierWindow
namespace FapSignedLogMoment.v1

/-- Signed logarithmic moment of the original Fap400/m80 window. The proof
combines actual source-first C moment outputs, an all-real quartic cosine
remainder, and continuous signed-integral bounds. This is an original derived
bound; it is not attributed as a statement of the BR paper. -/
def signed_log_cap : Prop :=
  (∫ u : ℝ, |inverseCosine (affineSpectrum FapFourierNorm.v2.Tables.affineNodes 80) u| *
    log |u|) ≤ -(2303 / 2000 : ℝ)

end FapSignedLogMoment.v1

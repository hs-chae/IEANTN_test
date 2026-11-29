/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.AffineFourierWindow
import IEANTN.Nodes.FapFourierNorm.v2.Tables
noncomputable section
open Real MeasureTheory IEANTN.AffineFourierWindow
namespace FapSignedLogMoment.v3
/-- Localized weighted mass from205 projections of the unchanged actual C FFT
buffer, exact C moments, logarithmic tangents and the total norm. Original
finite errors and constants are retained; this is an original derived estimate. -/
def signed_log_cap : Prop :=
  (∫ u : ℝ, |inverseCosine (affineSpectrum FapFourierNorm.v2.Tables.affineNodes 80) u| *
    log |u|) ≤ -(13648 / 10000 : ℝ)
end FapSignedLogMoment.v3

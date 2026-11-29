/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.ErrorTerms

noncomputable section
namespace FiniteThetaSafe.v1
open Real

/-- Derived safe all-real theta envelope from the existing psi estimate and all31
Büthe Table1 rows. It does not assert the refuted printed real-theta upper bound. -/
def bounds : Prop := ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x → x ≤ (10 : ℝ) ^ 19 →
  (60825 / 1000000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (1940785 / 1000000 : ℝ) * sqrt x

end FiniteThetaSafe.v1

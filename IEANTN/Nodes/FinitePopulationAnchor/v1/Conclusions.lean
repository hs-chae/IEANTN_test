/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant C23; source-preserving integration
-/
import IEANTN.Vocabulary.PrimeWindows
noncomputable section
open Real
namespace FinitePopulationAnchor.v1
/-- A genuine unconditional finite real bridge, checked by the original
rational logarithm/prime-count chain. No analytic estimate or RH is assumed. -/
def finite153 : Prop := ∀ x : ℝ, 153 ≤ x → x < 1423 →
  sqrt x < ((IEANTN.PrimeWindows.primesBetween x
    (x+(343827/160000:ℝ)*sqrt x*log x-(189/40:ℝ)*sqrt x)).card:ℝ)
end FinitePopulationAnchor.v1

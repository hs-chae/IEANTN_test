/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant C23; source-preserving integration
-/
import IEANTN.Vocabulary.PrimeWindows
noncomputable section
open Real
namespace PrimePopulationFrontier.v3
/-- The same shortened density-one window, with its onset1423 lowered to153
by an unconditional finite bridge. Named old tail assumptions are retained. -/
def shifted_sqrt153 : Prop := ∀ x : ℝ, 153 ≤ x →
  sqrt x < ((IEANTN.PrimeWindows.primesBetween x
    (x+(343827/160000:ℝ)*sqrt x*log x-(189/40:ℝ)*sqrt x)).card:ℝ)
end PrimePopulationFrontier.v3

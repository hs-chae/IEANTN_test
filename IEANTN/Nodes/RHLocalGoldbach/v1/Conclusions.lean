/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.CubePrimePockets

noncomputable section
open Real BigOperators IEANTN.CubePrimePockets
namespace RHLocalGoldbach.v1

/-- Many represented even sums; this never asserts every even is represented. -/
def represented_profile : Prop := ∀ n : ℕ, 1202605 ≤ n →
  (∀ s ∈ represented n, Even s ∧
    left n + right n - reach (right n) < (s : ℝ) ∧
    (s : ℝ) < left n + right n + reach (left n)) ∧
  (49 / 250 : ℝ) * sqrt (left n) - 1 < ((represented n).card : ℝ) ∧
  (2401 / 250000 : ℝ) * left n <
    ((∑ s ∈ represented n, IEANTN.CubePrimePockets.multiplicity n s : ℕ) : ℝ) ∧
  ∃ s ∈ represented n, ((2401 / 250000 : ℝ) * left n) /
    (1 + (reach (left n) + reach (right n)) / 2) < (IEANTN.CubePrimePockets.multiplicity n s : ℝ)

end RHLocalGoldbach.v1

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.CubePrimePockets

noncomputable section
open Real IEANTN.CubePrimePockets
namespace RHPrimeCubePockets.v1

/-- Two disjoint actual strict-prime pockets, with the original late onset. -/
def pocket_count : Prop := ∀ n : ℕ, 1202605 ≤ n →
  left n + reach (left n) < (left n + right n) / 2 ∧
  (left n + right n) / 2 < right n - reach (right n) ∧
  (49 / 500 : ℝ) * sqrt (left n) < ((leftPrimes n).card : ℝ) ∧
  (49 / 500 : ℝ) * sqrt (left n) < ((rightPrimes n).card : ℝ)

end RHPrimeCubePockets.v1

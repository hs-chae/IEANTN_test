/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.PrimeWindows

noncomputable section
open Real
namespace RHPrimeIndexFrontier.v2

/-- Actual contiguous prime block in the shortened window, with zero-based
nth-prime indexing and both endpoints strict. -/
def shifted_block1423 : Prop :=
  ∀ x : ℝ, 1423 ≤ x → ∀ m : ℕ, (m : ℝ) ≤ sqrt x →
    x < (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) ∧
      (Nat.nth Nat.Prime (Nat.primeCounting ⌊x⌋₊ + m) : ℝ) <
        x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x

/-- Every j-th successor prime up to floor(sqrt(p_n))+1 lies in that window.
There is no extra prime-growth hypothesis; p_n is the actual zero-based nth prime. -/
def growing_rank1423 : Prop :=
  ∀ n j : ℕ, 1423 ≤ (Nat.nth Nat.Prime n : ℝ) → 1 ≤ j →
    j ≤ ⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ + 1 →
    (Nat.nth Nat.Prime n : ℝ) < (Nat.nth Nat.Prime (n + j) : ℝ) ∧
      (Nat.nth Nat.Prime (n + j) : ℝ) <
        (Nat.nth Nat.Prime n : ℝ) + (343827 / 160000 : ℝ) *
          sqrt (Nat.nth Nat.Prime n : ℝ) * log (Nat.nth Nat.Prime n : ℝ) -
            (189 / 40 : ℝ) * sqrt (Nat.nth Nat.Prime n : ℝ)

end RHPrimeIndexFrontier.v2

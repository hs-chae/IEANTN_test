/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib

noncomputable section
namespace RHCubeOccupancy.v1

/-- Actual distinct primes strictly between the real endpoints, with all real
length fractions allowed. The exact threshold is not attained. -/
def uniformFour (lambda : ℝ) : Prop := ∀ n : ℕ, 9 ≤ n → ∀ x y : ℝ,
  (n : ℝ) ^ 3 ≤ x → y ≤ ((n : ℝ) + 1) ^ 3 →
  lambda * (((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3) ≤ y - x →
  ∃ s : Finset ℕ, s.card = 4 ∧
    ∀ p ∈ s, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) < y

def four_prime_profile : Prop := ∀ lambda : ℝ,
  uniformFour lambda ↔ (42 / 271 : ℝ) < lambda

end RHCubeOccupancy.v1

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.PrimeWindows
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting

noncomputable section
open Real
namespace RHRealCubePrimes.v1

/-- All real cube starts, including the exact strict-endpoint obstruction. -/
def four_prime_iff : Prop := ∀ z : ℝ, 0 ≤ z →
  (4 ≤ (IEANTN.PrimeWindows.primesBetween (z ^ 3) ((z + 1) ^ 3)).card ↔
    7 < (z + 1) ^ 3)

def mesh_density : Prop := ∀ z : ℝ, exp 8 ≤ z →
  (781 / 1000 : ℝ) * (((z + 1) ^ 3 - z ^ 3) / log ((z + 1) ^ 3)) <
    ((IEANTN.PrimeWindows.primesBetween (z ^ 3) ((z + 1) ^ 3)).card : ℝ)

/-- Zero-based prime index: any prime at or below the lower cube has its
fourth successor strictly below the upper cube, under the exact four-prime condition. -/
def fourth_successor : Prop := ∀ z : ℝ, 0 ≤ z → 7 < (z + 1) ^ 3 →
  ∀ n : ℕ, (Nat.nth Nat.Prime n : ℝ) ≤ z ^ 3 →
    (Nat.nth Nat.Prime (n + 4) : ℝ) < (z + 1) ^ 3

end RHRealCubePrimes.v1

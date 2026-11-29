/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.PrimeWindows

noncomputable section
open Real Set
namespace PrimePopulationFrontier.v1

/-- The original full real width-family/count, with onset exp24 lowered to
exp10. Both strict endpoints and the 4.2/log(x) count term are retained. -/
def full_family_exp10 : Prop :=
  ∀ c ∈ Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, exp 10 ≤ x →
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ)

/-- The entire smaller real width-family has the earlier onset1423. -/
def small_family1423 : Prop :=
  ∀ c ∈ Icc (103 / 100 : ℝ) 3, ∀ x : ℝ, 1423 ≤ x →
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ)

/-- Fixed density-one width, retaining the positive logarithmic count term.
This is an explicit1423 onset, distinct from new eventual coefficient2.0637. -/
def density_one1423 : Prop :=
  ∀ x : ℝ, 1423 ≤ x → (1 + (21 / 5 : ℝ) / log x) * sqrt x <
    ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ)

/-- Recovering count slack shortens the window by exactly4.725sqrt(x), while
keeping strictly more than sqrt(x) primes for every real x≥1423. -/
def shifted_sqrt1423 : Prop :=
  ∀ x : ℝ, 1423 ≤ x → sqrt x <
    ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x)).card : ℝ)

end PrimePopulationFrontier.v1

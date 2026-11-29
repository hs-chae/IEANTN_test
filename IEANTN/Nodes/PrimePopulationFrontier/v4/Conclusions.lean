/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.PrimeWindows

noncomputable section
open Real Set
namespace PrimePopulationFrontier.v4

/-- Complete original real width-family and count, at the source-valid1e10 onset. -/
def full_family_1e10 : Prop :=
  ∀ c ∈ Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x →
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ)

/-- Density-one family member retaining the full positive logarithmic term. -/
def density_one_1e10 : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x → (1 + (21 / 5 : ℝ) / log x) * sqrt x <
    ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ)

/-- The safe source envelope supports the full shortened sqrt-count ray. -/
def shifted_sqrt_1e10 : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x → sqrt x <
    ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x)).card : ℝ)

/-- Source-safe finite density-one count. No RH or asymptotic tail is needed. -/
def finite_sqrt_1e18 : Prop :=
  ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (10 : ℝ)^18 → sqrt x <
    ((IEANTN.PrimeWindows.primesBetween x
      (x + sqrt x * (log x + (377 / 200 : ℝ)))).card : ℝ)

end PrimePopulationFrontier.v4

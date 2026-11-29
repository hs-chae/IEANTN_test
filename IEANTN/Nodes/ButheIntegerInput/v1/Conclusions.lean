/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Vocabulary.ErrorTerms

noncomputable section
namespace ButheIntegerInput.v1

/-- Integer restriction of Büthe, Math.Comp.87(2018), Theorem2 equation(1.6),
printed1992. The all-real statement fails at1426.5. This weaker integer input
is retained as an explicit literature premise, not a new proof of all cases.
Correct real interpolation requires an added unit. -/
def theta_upper_integer : Prop :=
  ∀ n : ℕ, 1423 ≤ n → (n : ℝ) ≤ 10 ^ (19 : ℕ) →
    (n : ℝ) - Chebyshev.theta n ≤ (195 / 100 : ℝ) * Real.sqrt n

end ButheIntegerInput.v1

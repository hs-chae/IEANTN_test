/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

noncomputable section
open Real
namespace FinitePsiSource.v1

/-- Unconditional finite bound at every real point, including both endpoints.
The C program checks all integer endpoint cells101..12000; the proof covers
prime-power jumps and the distinct right-endpoint square-root normalization. -/
def psi_08033 : Prop :=
  ∀ x : ℝ, 101 ≤ x → x ≤ 12000 →
    |Chebyshev.psi x - x| ≤ (8033 / 10000 : ℝ) * sqrt x

/-- An actual downstream directional theta consumer of the finite psi node.
No corresponding lower theta deviation is asserted. -/
def theta_upper_08033 : Prop :=
  ∀ x : ℝ, 101 ≤ x → x ≤ 12000 →
    Chebyshev.theta x - x ≤ (8033 / 10000 : ℝ) * sqrt x

end FinitePsiSource.v1

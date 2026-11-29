/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

/-! Exact all-real output of the two-term range-reduced C source program.
This node records the mathematical output only; the associated solution proves
source correspondence, actual modeled source execution, and numerical soundness. -/
namespace FinitePsiSource.v2
open Real

def psi_08032351 : Prop := ∀ x : ℝ, 101 ≤ x → x < 12001 →
  |Chebyshev.psi x - x| ≤ (8032351 / 10000000 : ℝ) * sqrt x

end FinitePsiSource.v2

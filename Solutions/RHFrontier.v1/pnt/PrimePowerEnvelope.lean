/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Exact signed prime-power transport. The source inequalities are Mathlib's
proved three-root bounds; no RH, numerical provider or literature axiom is
introduced by this analytic bridge. The child bounds are independently supplied
and may come from different verified finite or analytic providers. -/

namespace RHFrontier.PNT

open Real

noncomputable def rootAt (x : ℝ) (m : ℕ) : ℝ := x ^ (m : ℝ)⁻¹

theorem signed_theta_from_children
    {x E l₂ u₂ l₃ u₃ l₅ u₅ l₇ u₇ : ℝ}
    (hx : 0 ≤ x) (hmain : |Chebyshev.psi x - x| ≤ E)
    (h₂ : l₂ ≤ Chebyshev.psi (rootAt x 2) ∧ Chebyshev.psi (rootAt x 2) ≤ u₂)
    (h₃ : l₃ ≤ Chebyshev.psi (rootAt x 3) ∧ Chebyshev.psi (rootAt x 3) ≤ u₃)
    (h₅ : l₅ ≤ Chebyshev.psi (rootAt x 5) ∧ Chebyshev.psi (rootAt x 5) ≤ u₅)
    (h₇ : l₇ ≤ Chebyshev.psi (rootAt x 7) ∧ Chebyshev.psi (rootAt x 7) ≤ u₇) :
    -E - (u₂ + u₃ + u₅) ≤ Chebyshev.theta x - x ∧
      Chebyshev.theta x - x ≤ E - (l₂ + l₃ + l₇) := by
  have upper := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have lower := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx
  change Chebyshev.psi x - Chebyshev.theta x ≤
    Chebyshev.psi (rootAt x 2) + Chebyshev.psi (rootAt x 3) +
      Chebyshev.psi (rootAt x 5) at upper
  change Chebyshev.psi (rootAt x 2) + Chebyshev.psi (rootAt x 3) +
    Chebyshev.psi (rootAt x 7) ≤ Chebyshev.psi x - Chebyshev.theta x at lower
  obtain ⟨mainLower, mainUpper⟩ := abs_le.mp hmain
  constructor
  · linarith [h₂.2, h₃.2, h₅.2]
  · linarith [h₂.1, h₃.1, h₇.1]

#print axioms signed_theta_from_children

end RHFrontier.PNT

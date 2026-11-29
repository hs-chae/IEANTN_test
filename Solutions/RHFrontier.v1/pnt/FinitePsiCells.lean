/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! A continuum consumer for numerical prime-power certificates.
The certificate is about the actual Chebyshev function at integer cells.
This module introduces no numerical axiom and does not by itself claim PV.
The concrete C-source provider must discharge every certificate hypothesis. -/

namespace RHFrontier.PNT

open Real

theorem cell_error_from_squared_budget {x n s lo hi D c : ℝ}
    (hn : 0 ≤ n) (hx : n ≤ x) (hx' : x ≤ n + 1)
    (hs : lo ≤ s ∧ s ≤ hi) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hupper : hi - n ≤ D) (hlower : n + 1 - lo ≤ D)
    (hsquare : D ^ 2 ≤ c ^ 2 * n) :
    |s - x| ≤ c * sqrt x := by
  have hx0 : 0 ≤ x := hn.trans hx
  have absolute : |s - x| ≤ D := by
    apply abs_le.mpr
    constructor <;> linarith [hs.1, hs.2]
  have budget : D ^ 2 ≤ (c * sqrt x) ^ 2 := by
    rw [mul_pow, sq_sqrt hx0]
    exact hsquare.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg c))
  exact absolute.trans ((sq_le_sq₀ hD (mul_nonneg hc (sqrt_nonneg x))).mp budget)

#print axioms cell_error_from_squared_budget

end RHFrontier.PNT

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib

/-!
# Strict endpoint transfer

A right-closed source interval gives a strict interval after any strict
increase in its coefficient. The source interval is an explicit hypothesis;
this file neither assumes RH as an axiom nor proves an external paper.
-/
namespace RHFrontier.Endpoint

theorem closed_to_strict_prime_interval
    {x c d : ℝ} (hx : 4 ≤ x) (hcd : c < d)
    (h : ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x + c * Real.sqrt x * Real.log x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) < x + d * Real.sqrt x * Real.log x := by
  rcases h with ⟨p, hp, hxp, hpr⟩
  refine ⟨p, hp, hxp, hpr.trans_lt ?_⟩
  have hpos : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hpos
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hcd hs) hl) x

/-- A conditional strict corollary of the right-closed coefficient in Malko,
Theorem 1. This statement does not assert that its source premise has been proved. -/
theorem malko_strict_corollary
    (h : ∀ x : ℝ, 4 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ x + (851051124384193 / 1000000000000000 : ℝ) *
        Real.sqrt x * Real.log x) :
    ∀ x : ℝ, 4 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) < x + (851051124384194 / 1000000000000000 : ℝ) *
        Real.sqrt x * Real.log x := by
  intro x hx
  exact closed_to_strict_prime_interval hx (by norm_num) (h x hx)

#print axioms closed_to_strict_prime_interval
#print axioms malko_strict_corollary
end RHFrontier.Endpoint

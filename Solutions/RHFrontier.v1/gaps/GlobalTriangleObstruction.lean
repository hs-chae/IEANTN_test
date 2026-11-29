/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Real
namespace RHFrontier.GlobalTriangle

/-- Normalized cost of twice the refined global Chebyshev error envelope.
This definition describes the triangle-budget calculation only. -/
def normalizedStartingError (L : ℝ) : ℝ := (L-log L)/(4*π)


theorem log_le_half (L : ℝ) (hL : 0 < L) : log L ≤ L/2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < L / 2 by positivity)
  rw [Real.log_div (ne_of_gt hL) (by norm_num : (2 : ℝ) ≠ 0)] at h
  have ht := Real.log_two_lt_d9
  linarith

theorem starting_error_grows (L : ℝ) (hL : 0 < L) :
    L/(8*π) ≤ normalizedStartingError L := by
  have h := log_le_half L hL
  dsimp [normalizedStartingError]
  apply (div_le_div_iff₀ (by positivity : 0 < 8 * π) (by positivity : 0 < 4 * π)).2
  nlinarith [Real.pi_pos]

theorem fixed_coefficient_triangle_fails (c L : ℝ) (hL : 0 < L) (hlarge : 8*π*c < L) :
    c-normalizedStartingError L < 0 := by
  have h := starting_error_grows L hL
  have hc : c < L / (8 * π) := by
    apply (lt_div_iff₀ (by positivity : 0 < 8 * π)).2
    nlinarith
  linarith

#print axioms log_le_half
#print axioms starting_error_grows
#print axioms fixed_coefficient_triangle_fails
end RHFrontier.GlobalTriangle

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FinitePopulationLocal

noncomputable section
namespace RHFrontier.FinitePopulationLocal
open Real

/-- Exact same sqrt-count objective, compared to the established shortened
343827/160000-width family. This pure width comparison needs no RH or theta input. -/
theorem shorter_than_shifted {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) :
    endpoint x < x + (343827 / 160000 : ℝ) * sqrt x * log x -
      (189 / 40 : ℝ) * sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlower : (9 / 10 : ℝ) ≤ log 10 := by
    have hh := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hL : 9 ≤ log x := by
    have hh := log_le_log (show (0 : ℝ) < 10^10 by norm_num) hx
    rw [log_pow] at hh
    norm_num at hh
    linarith
  have coefficient : 0 < ((343827 / 160000 : ℝ) - 1) * log x -
      (189 / 40 + 377 / 200) := by linarith
  have positive := mul_pos (sqrt_pos.2 hx0) coefficient
  unfold endpoint
  nlinarith

end RHFrontier.FinitePopulationLocal

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheTail196

/-! A positive theta deficit without Table 1. The separate published global
psi computation and the finite psi band remain explicit hypotheses. -/
namespace ButheRepair.Analytic
open Real

theorem theta_lower_005_tail (global : GlobalPsiBand) {x : ℝ}
    (hx : 5*(10 : ℝ)^10 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have hx1 : 1 ≤ x := by norm_num at hx; linarith only [hx]
  obtain ⟨lo5,hi2⟩ := tail_child_domains hx hX
  have h52 := root_antitone hx1 (m := 2) (n := 5) (by decide) (by decide)
  have f0 := abs_le.mp (global x (by norm_num at hx; linarith only [hx]) hX)
  have f2 := abs_le.mp (global (root x 2) (lo5.trans_le h52) hi2)
  rw [sqrt_root hx0 (by decide)] at f2
  norm_num only [Nat.reduceMul, root_two] at f2
  have cp := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
    Chebyshev.psi (root x 7) ≤ Chebyshev.psi x-Chebyshev.theta x at cp
  rw [root_two] at cp
  have h4 := root_ratio_le hx0 (q := 10) (by norm_num) (k := 4) (by decide)
    ((show (10 : ℝ)^(2*4) ≤ 5*(10 : ℝ)^10 by norm_num).trans hx)
  norm_num at h4
  linarith only [f0.1, f2.2, cp, h4, sqrt_nonneg x,
    Chebyshev.psi_nonneg (root x 3), Chebyshev.psi_nonneg (root x 7)]

theorem theta_lower_005_without_table (finite : FinitePsiBand) (global : GlobalPsiBand)
    {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x := by
  by_cases early : x ≤ 5*(10 : ℝ)^10
  · have lo := (finite_analytic_caps finite global hx early).1
    linarith only [lo, sqrt_nonneg x]
  · exact theta_lower_005_tail global (le_of_not_ge early) hX

#print axioms theta_lower_005_tail
#print axioms theta_lower_005_without_table
end ButheRepair.Analytic

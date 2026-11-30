/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheAnalyticTransfer

/-! Table-free high-range transfer. The global ψ input remains explicit; this
module does not assert source-first verification of the original zero sums. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace ButheRepair.Analytic

/-- All nontrivial child inputs to Costa–Pereira lie in the global ψ domain. -/
theorem tail_child_domains {x : ℝ} (hx : 5 * (10 : ℝ)^10 ≤ x)
    (hX : x ≤ (10 : ℝ)^19) :
    11 < root x 5 ∧ root x 2 ≤ (10 : ℝ)^19 := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  constructor
  · apply (lt_root_iff hx0 (by norm_num : (0 : ℝ) ≤ 11) (by decide)).mpr
    norm_num at hx ⊢
    linarith only [hx]
  · apply (root_le_iff hx0 (by positivity) (by decide)).mpr
    norm_num at hX ⊢
    linarith only [hX]

/-- The separate global ψ estimate suffices for a 1.96 absolute θ bound. -/
theorem theta_abs_196_tail (global : GlobalPsiBand) {x : ℝ}
    (hx : 5 * (10 : ℝ)^10 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |x - Chebyshev.theta x| ≤ (49 / 25 : ℝ) * sqrt x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have hx1 : 1 ≤ x := by norm_num at hx; linarith only [hx]
  obtain ⟨lo5, hi2⟩ := tail_child_domains hx hX
  have h32 := root_antitone hx1 (m := 2) (n := 3) (by decide) (by decide)
  have h52 := root_antitone hx1 (m := 2) (n := 5) (by decide) (by decide)
  have h53 := root_antitone hx1 (m := 3) (n := 5) (by decide) (by decide)
  have f0 := abs_le.mp (global x (by norm_num at hx; linarith only [hx]) hX)
  have f2 := abs_le.mp (global (root x 2) (lo5.trans_le h52) hi2)
  have f3 := abs_le.mp (global (root x 3) (lo5.trans_le h53) (h32.trans hi2))
  have f5 := abs_le.mp (global (root x 5) lo5 (h52.trans hi2))
  rw [sqrt_root hx0 (by decide)] at f2 f3 f5
  norm_num only [Nat.reduceMul, root_two] at f2 f3 f5
  have cpU := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  change Chebyshev.psi x - Chebyshev.theta x ≤
    Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 5) at cpU
  rw [root_two] at cpU
  have h3 := root_ratio_le hx0 (q := 60) (by norm_num) (k := 3) (by decide)
    ((show (60 : ℝ)^(2 * 3) ≤ 5 * (10 : ℝ)^10 by norm_num).trans hx)
  have h4 := root_ratio_le hx0 (q := 43 / 2) (by norm_num) (k := 4) (by decide)
    ((show (43 / 2 : ℝ)^(2 * 4) ≤ 5 * (10 : ℝ)^10 by norm_num).trans hx)
  have h5 := root_ratio_le hx0 (q := 23 / 2) (by norm_num) (k := 5) (by decide)
    ((show (23 / 2 : ℝ)^(2 * 5) ≤ 5 * (10 : ℝ)^10 by norm_num).trans hx)
  have h6 := root_ratio_le hx0 (q := 15 / 2) (by norm_num) (k := 6) (by decide)
    ((show (15 / 2 : ℝ)^(2 * 6) ≤ 5 * (10 : ℝ)^10 by norm_num).trans hx)
  have h10 := root_ratio_le hx0 (q := 10 / 3) (by norm_num) (k := 10) (by decide)
    ((show (10 / 3 : ℝ)^(2 * 10) ≤ 5 * (10 : ℝ)^10 by norm_num).trans hx)
  norm_num at h3 h4 h5 h6 h10
  apply abs_le.mpr
  constructor
  · linarith only [f0.1, Chebyshev.theta_le_psi x, sqrt_nonneg x]
  · linarith only [f0.2, f2.1, f3.1, f5.1, cpU, h3, h4, h5, h6, h10,
      sqrt_nonneg x]

/-- The finite ψ band and global ψ band suffice, without Table 1. -/
theorem theta_abs_196_without_table (finite : FinitePsiBand) (global : GlobalPsiBand)
    {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |x - Chebyshev.theta x| ≤ (49 / 25 : ℝ) * sqrt x := by
  by_cases early : x ≤ 5 * (10 : ℝ)^10
  · obtain ⟨lo, hi⟩ := finite_analytic_caps finite global hx early
    apply abs_le.mpr
    constructor <;> linarith only [lo, hi, sqrt_nonneg x]
  · exact theta_abs_196_tail global (le_of_lt (lt_of_not_ge early)) hX

#print axioms theta_abs_196_tail
#print axioms theta_abs_196_without_table
end ButheRepair.Analytic

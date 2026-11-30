/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanPhiIteration

/-! The exact five-stage coefficient and its safe outward decimal bound.
This is the actual limited-u counting theorem, not a full-range coefficient claim. -/
namespace ButheRepair.FanPomerance.ExactBudget
open Real RealCounts Iteration

theorem coefficient_eq : baseCoefficient*factorCap^5 =
    (21733603081216/36227314821875 : ℝ) := by
  norm_num [baseCoefficient,factorCap]

theorem coefficient_lt_decimal : (21733603081216/36227314821875 : ℝ) < 0.599924 := by
  norm_num

theorem phi_le_exact_budget (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
    (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) ≤ (21733603081216/36227314821875 : ℝ)*x/Real.log y := by
  have count := (after_steps finitePsi globalPsi largeInput base 5) x y hy h2 h8
  rw [coefficient_eq] at count
  exact count

theorem phi_lt_decimal (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
    (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) < (0.599924 : ℝ)*x/Real.log y := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := (pow_pos hy0 2).trans_le h2
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  exact (phi_le_exact_budget finitePsi globalPsi largeInput base hy h2 h8).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right coefficient_lt_decimal hx0) hlog)

end ButheRepair.FanPomerance.ExactBudget

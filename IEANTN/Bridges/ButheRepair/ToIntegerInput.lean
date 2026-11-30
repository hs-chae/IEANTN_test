/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import IEANTN.Nodes.ButheRepair.v1.Conclusions
import IEANTN.Nodes.ButheIntegerInput.v1.Conclusions
import Mathlib.Tactic.NormNum.Prime

/-!
The existing integer interface survives the refuted all-real statement. The
corrected real bound covers n ≥ 1427; the only omitted integers lie between1423
and1426. Their theta values coincide because1424,1425 and1426 are composite.
The independently proved coefficient bracket then supplies their ample slack.
Only conclusions are imported; no Solution proof or false theta hypothesis is used.
-/
namespace IEANTN.Bridges.ButheRepair
open Real Finset

theorem theta_initial_integer_eq {n : Nat} (hlo : 1423 ≤ n) (hhi : n ≤ 1426) :
    Chebyshev.theta n = Chebyshev.theta 1426 := by
  have sets : Nat.primesLE n = Nat.primesLE 1426 := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨hp.trans hhi,hprime⟩
    · rintro ⟨hp,hprime⟩
      refine ⟨?_,hprime⟩
      by_contra hn
      have cases : p=1424 ∨ p=1425 ∨ p=1426 := by omega
      rcases cases with rfl | rfl | rfl <;> norm_num at hprime
  have endpoint := Chebyshev.theta_eq_sum_primesLE_log 1426
  norm_num only [Nat.cast_ofNat] at endpoint
  rw [Chebyshev.theta_eq_sum_primesLE_log n,endpoint,sets]

/-- Reconnect the existing statement without changing its coefficient or threshold. -/
theorem theta_upper_integer_of_repair
    (upper : _root_.ButheRepair.v1.global_upper_195)
    (bracket : _root_.ButheRepair.v1.optimum_bracket) :
    ButheIntegerInput.v1.theta_upper_integer := by
  intro n hlo hhi
  rw [show (195/100 : ℝ) = 39/20 by norm_num]
  by_cases hn : 1427 ≤ n
  · exact upper n (by exact_mod_cast hn) hhi
  · have low : n ≤ 1426 := by omega
    rw [theta_initial_integer_eq hlo low]
    have hcoefficient : _root_.ButheRepair.v1.optimumCoefficient < (197/100 : ℝ) := by
      have hbound := bracket.2
      linarith
    have hs0 : (0 : ℝ) < Real.sqrt 1427 := by positivity
    have hsquare := Real.sq_sqrt (show (0 : ℝ)≤1427 by norm_num)
    have hsupper : Real.sqrt (1427 : ℝ) < 1889/50 := by nlinarith [Real.sqrt_nonneg (1427 : ℝ)]
    have hidentity : 1427-Chebyshev.theta 1426 =
        _root_.ButheRepair.v1.optimumCoefficient*Real.sqrt 1427 := by
      unfold _root_.ButheRepair.v1.optimumCoefficient
      field_simp
    have hbound : 1427-Chebyshev.theta 1426 < (197/100 : ℝ)*(1889/50) := by
      rw [hidentity]
      exact (mul_lt_mul_of_pos_right hcoefficient hs0).trans_le
        (mul_le_mul_of_nonneg_left hsupper.le (by norm_num))
    have hnR : (1423 : ℝ) ≤ n := by exact_mod_cast hlo
    have hnU : (n : ℝ) ≤ 1426 := by exact_mod_cast low
    have hnSquare := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ)≤n)
    have hnSqrt0 := Real.sqrt_nonneg (n : ℝ)
    have hnSqrt : (943/25 : ℝ) ≤ Real.sqrt n := by nlinarith
    nlinarith

end IEANTN.Bridges.ButheRepair

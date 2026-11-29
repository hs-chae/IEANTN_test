/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib

noncomputable section
open Real Set
namespace RHFrontier.Taylor

theorem cos_quartic_remainder (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 / 720 := by
  by_cases hx : x = 0
  · subst x
    norm_num
  have hne : (0 : ℝ) ≠ x := Ne.symm hx
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 5) hne Real.contDiff_cos.contDiffOn
  have hd (k : ℕ) : iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_cos.contDiffAt left_mem_uIcc
  have h0 : iteratedDeriv 0 Real.cos 0 = 1 := by simp
  have h1 : iteratedDeriv 1 Real.cos 0 = 0 := by
    simpa using congrFun (Real.iteratedDeriv_odd_cos 0) (0 : ℝ)
  have h2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    simpa using congrFun (Real.iteratedDeriv_even_cos 1) (0 : ℝ)
  have h3 : iteratedDeriv 3 Real.cos 0 = 0 := by
    simpa using congrFun (Real.iteratedDeriv_odd_cos 1) (0 : ℝ)
  have h4 : iteratedDeriv 4 Real.cos 0 = 1 := by
    simpa using congrFun (Real.iteratedDeriv_even_cos 2) (0 : ℝ)
  have h5 : iteratedDeriv 5 Real.cos 0 = 0 := by
    simpa using congrFun (Real.iteratedDeriv_odd_cos 2) (0 : ℝ)
  have hp : taylorWithinEval Real.cos 5 (Set.uIcc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    rw [taylor_within_apply]
    simp_rw [hd]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]
    ring
  rw [hp] at he
  norm_num at he
  have hb := Real.abs_cos_le_one y
  calc
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| =
        |-(Real.cos y * x ^ 6) / 720| := congrArg abs he
    _ = |Real.cos y| * |x| ^ 6 / 720 := by
      rw [abs_div, abs_neg, abs_mul, abs_pow]
      norm_num
    _ ≤ 1 * |x| ^ 6 / 720 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity)) (by norm_num)
    _ = |x| ^ 6 / 720 := by ring

#print axioms cos_quartic_remainder
end RHFrontier.Taylor

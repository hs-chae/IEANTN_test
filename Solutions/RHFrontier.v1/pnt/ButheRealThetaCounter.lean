/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib
import FiniteLogBounds
import IEANTN.Nodes.Buthe.v1.Conclusions

/-! A kernel-only finite counterexample to the printed all-real theta bound.
The logarithm inequalities are already proved for the exact source model.
No native execution, new axiom or numerical premise is used. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace RHFrontier.PNT.ButheRealCounter
open Real Finset RHFrontier.FinitePsiPV

@[reducible] def upperWord : ℕ :=
  ∑ p ∈ Nat.primesLE 1426, (Model.logLower p + 896)

theorem upper_word_small : upperWord ≤ 1352830000000 := by
  unfold upperWord
  decide +kernel

theorem theta_nat_sum_upper (n : ℕ) (hn : n ≤ 16383) :
    Chebyshev.theta (n : ℝ) ≤
      ((∑ p ∈ Nat.primesLE n, (Model.logLower p + 896) : ℕ) : ℝ) / 1000000000 := by
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
  calc
    (∑ p ∈ Nat.primesLE n, log p) ≤
        ∑ p ∈ Nat.primesLE n, ((Model.logLower p : ℝ) + 896) / 1000000000 := by
      apply Finset.sum_le_sum
      intro p hp
      have hr : 2 ≤ p ∧ p ≤ n := by
        rw [Nat.primesLE_eq_filter_Icc_two] at hp
        exact Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact (LogBounds.logLower_spec p hr.1 (hr.2.trans hn)).2
    _ = ((∑ p ∈ Nat.primesLE n, (Model.logLower p + 896) : ℕ) : ℝ) / 1000000000 := by
      simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_ofNat]
      exact (Finset.sum_div (Nat.primesLE n) (fun p => (Model.logLower p : ℝ) + 896) (1000000000 : ℝ)).symm

theorem theta_nat_upper (n B : ℕ) (hn : n ≤ 16383)
    (hword : ∑ p ∈ Nat.primesLE n, (Model.logLower p + 896) ≤ B) :
    Chebyshev.theta (n : ℝ) ≤ (B : ℝ) / 1000000000 := by
  exact (theta_nat_sum_upper n hn).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hword) (by norm_num))

theorem theta_upper : Chebyshev.theta ((2853 : ℝ) / 2) ≤ 135283 / 100 := by
  have hf : ⌊(2853 : ℝ) / 2⌋₊ = 1426 := by norm_num
  have bound := theta_nat_upper 1426 1352830000000 (by norm_num) upper_word_small
  have scaled : (1352830000000 : ℝ) / 1000000000 = 135283 / 100 := by norm_num
  rw [Chebyshev.theta_eq_theta_coe_floor, hf]
  calc
    Chebyshev.theta (1426 : ℝ) ≤ (1352830000000 : ℝ) / 1000000000 := by
      simpa only [Nat.cast_ofNat] using bound
    _ = 135283 / 100 := scaled

 theorem counterexample :
    (195 / 100 : ℝ) * sqrt ((2853 : ℝ) / 2) <
      (2853 : ℝ) / 2 - Chebyshev.theta ((2853 : ℝ) / 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2853 / 2)
  have hn := Real.sqrt_nonneg ((2853 : ℝ) / 2)
  have hu : sqrt ((2853 : ℝ) / 2) < 3777 / 100 := by nlinarith only [hs, hn]
  linarith only [theta_upper, hu]

 theorem refutes_printed_all_real_theta : ¬ Buthe.v1.theorem_2_theta := by
  intro h
  have bad := h ((2853 : ℝ) / 2) (by norm_num) (by norm_num)
  linarith only [bad, counterexample]

#print axioms upper_word_small
#print axioms theta_upper
#print axioms counterexample
#print axioms refutes_printed_all_real_theta
end RHFrontier.PNT.ButheRealCounter

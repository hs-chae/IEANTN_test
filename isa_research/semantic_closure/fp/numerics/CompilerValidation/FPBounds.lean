/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FKS2Scalar.Result

-- Recheck the original mathematical proof using kernel comparisons on its finite data.
namespace CompilerValidation.FPSource.Certified
open FKS2Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem sum1_checks : ∀ k ∈ Finset.Icc 3 43,
    expCheck (x1 k) (expLo (x1 k)) (expHi (x1 k)) = true := by
  decide +kernel

theorem sum2_checks : ∀ k ∈ Finset.Icc 3 44,
    expCheck (x2lo k) (expLo (x2lo k)) (expHi (x2lo k)) = true ∧
    expCheck (x2hi k) (expLo (x2hi k)) (expHi (x2hi k)) = true := by
  decide +kernel

theorem sum1_bounds : (s1lo : ℝ) ≤ sum1 ∧ sum1 ≤ (s1hi : ℝ) := by
  simp only [s1lo, s1hi, Rat.cast_sum, sum1]
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    have h := (expCheck_sound (sum1_checks k hk)).1
    simpa [x1] using h
  · apply Finset.sum_le_sum
    intro k hk
    have h := (expCheck_sound (sum1_checks k hk)).2
    simpa [x1] using h

theorem sum2_bounds : (s2lo : ℝ) ≤ sum2 ∧ sum2 ≤ (s2hi : ℝ) := by
  simp only [s2lo, s2hi, Rat.cast_sum, sum2]
  constructor
  · apply Finset.sum_le_sum
    intro k hk
    exact (expCheck_sound (sum2_checks k hk).1).1.trans
      (Real.exp_le_exp.mpr (x2_bounds k hk).1)
  · apply Finset.sum_le_sum
    intro k hk
    exact (Real.exp_le_exp.mpr (x2_bounds k hk).2).trans
      (expCheck_sound (sum2_checks k hk).2).2

theorem z_exp_checks :
    expCheck (2 * zLo) (expLo (2 * zLo)) (expHi (2 * zLo)) = true ∧
    expCheck (2 * zHi) (expLo (2 * zHi)) (expHi (2 * zHi)) = true ∧
    expCheck (-15) (expLo (-15)) (expHi (-15)) = true ∧
    expCheck (-20) (expLo (-20)) (expHi (-20)) = true := by
  decide +kernel

theorem target_enclosure : (nuLo : ℝ) ≤ exactTarget ∧ exactTarget ≤ (nuHi : ℝ) := by
  have hs1 := sum1_bounds
  have hs2 := sum2_bounds
  have hr := root_bounds
  have he15 := expCheck_sound z_exp_checks.2.2.1
  have he20 := expCheck_sound z_exp_checks.2.2.2
  simp only [Rat.cast_neg, Rat.cast_ofNat] at he15 he20
  have heL := (expCheck_sound z_exp_checks.1).1
  have heU := (expCheck_sound z_exp_checks.2.1).2
  simp only [Rat.cast_mul, Rat.cast_ofNat] at heL heU
  have hzL : (expLo (2 * zLo) : ℝ) ≤ Real.exp (2 * Real.sqrt (30 / 5.5666305)) :=
    heL.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.2.1 (by norm_num)))
  have hzU : Real.exp (2 * Real.sqrt (30 / 5.5666305)) ≤ (expHi (2 * zHi) : ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.2.2 (by norm_num))).trans heU
  have hc : (0 : Rat) ≤ uLo ∧ 0 ≤ expLo (2 * zLo) ∧ 0 ≤ expLo (-15) ∧
      0 ≤ expLo (-20) ∧ 0 ≤ s1lo ∧ 0 ≤ s2lo := by decide +kernel
  have hn0 : (0 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hc.1
  have hn1 : (0 : ℝ) ≤ (expLo (2 * zLo) : ℝ) := by exact_mod_cast hc.2.1
  have hn2 : (0 : ℝ) ≤ (expLo (-15) : ℝ) := by exact_mod_cast hc.2.2.1
  have hn3 : (0 : ℝ) ≤ (expLo (-20) : ℝ) := by exact_mod_cast hc.2.2.2.1
  have hn4 : (0 : ℝ) ≤ (s1lo : ℝ) := by exact_mod_cast hc.2.2.2.2.1
  have hn5 : (0 : ℝ) ≤ (s2lo : ℝ) := by exact_mod_cast hc.2.2.2.2.2
  have hsum1 : (0 : ℝ) ≤ sum1 := hn4.trans hs1.1
  have hsum2 : (0 : ℝ) ≤ sum2 := hn5.trans hs2.1
  have hnu : (0 : ℝ) ≤ (uHi : ℝ) := (Real.sqrt_nonneg _).trans hr.2.1
  have hne : (0 : ℝ) ≤ (expHi (2 * zHi) : ℝ) := (Real.exp_nonneg _).trans hzU
  have hns1 : (0 : ℝ) ≤ (s1hi : ℝ) := hsum1.trans hs1.2
  have hns2 : (0 : ℝ) ≤ (s2hi : ℝ) := hsum2.trans hs2.2
  rw [target_normalization]
  unfold normalized nuLo nuHi
  push_cast
  constructor
  · gcongr
    all_goals
      first
      | exact hr.1
      | exact hzL
      | exact he15.1
      | exact he20.1
      | exact hs1.1
      | exact hs2.1
  · gcongr
    all_goals
      first
      | exact hr.2.1
      | exact hzU
      | exact he15.2
      | exact he20.2
      | exact hs1.2
      | exact hs2.2

theorem rational_certificate :
    q - E ≤ nuLo ∧ nuHi ≤ q + E ∧ 0 ≤ E ∧ E ≤ 1 / 10 ^ 12 ∧
    q + E ≤ Bpoc ∧ 63376 / 10 ^ 11 < q - E := by
  decide +kernel

theorem forward_error : |(q : ℝ) - exactTarget| ≤ (E : ℝ) := by
  have hc := rational_certificate
  have hl : (q : ℝ) - (E : ℝ) ≤ (nuLo : ℝ) := by
    simpa only [Rat.cast_sub] using (Rat.cast_le (K := ℝ)).2 hc.1
  have hu : (nuHi : ℝ) ≤ (q : ℝ) + (E : ℝ) := by
    simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 hc.2.1
  rw [abs_le]
  constructor <;> linarith [target_enclosure.1, target_enclosure.2]

#print axioms forward_error
end CompilerValidation.FPSource.Certified

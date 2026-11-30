/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import LichtmanPomeranceIntegralBudget

/-! An actual finite block of the paper's saddle-point observable sigma_1(a,y), a=1/2. -/
namespace ButheRepair.LichtmanPomerance
open Real Finset MeasureTheory

noncomputable def sigma1Block (a : ℝ) (m n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc m n, logPrime p / ((p : ℝ) ^ a - 1)

noncomputable def sigmaHalfBlock (m n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc m n, logPrime p / (Real.sqrt p - 1)

/-- Section4.1 lower approximation from Lemma4.1, with a=1/2. -/
noncomputable def publishedSigmaLower (theta0 : ℝ) : ℝ :=
  2 * (Real.sqrt 2100 - Real.sqrt 2000) - Real.log (21 / 20) +
    (2000 - theta0) / Real.sqrt 2000 - 2

/-- Section4.1 upper approximation includes its displayed multiplicative factor. -/
noncomputable def publishedSigmaUpper (theta0 : ℝ) : ℝ :=
  (Real.sqrt 2000 / (Real.sqrt 2000 - 1)) *
    (2 * (Real.sqrt 2100 - Real.sqrt 2000) + (2000 - theta0) / Real.sqrt 2000)

theorem sigma1_half_eq (m n : ℕ) : sigma1Block (1 / 2) m n = sigmaHalfBlock m n := by
  unfold sigma1Block sigmaHalfBlock
  apply Finset.sum_congr rfl
  intro p hp
  rw [Real.sqrt_eq_rpow]

theorem sigmaHalf_from_theta_enclosures {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n)
    {lm um ln un : ℝ} (hml : lm ≤ Chebyshev.theta m) (hmu : Chebyshev.theta m ≤ um)
    (hnl : ln ≤ Chebyshev.theta n) (hnu : Chebyshev.theta n ≤ un) :
    (ln - um) / (Real.sqrt n - 1) ≤ sigmaHalfBlock m n ∧
      sigmaHalfBlock m n ≤ (un - lm) / (Real.sqrt m - 1) := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast hm
  have hms : 1 < Real.sqrt (m : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sqrt_nonneg (m : ℝ)]
  have hns : 1 < Real.sqrt (n : ℝ) :=
    lt_of_lt_of_le hms (Real.sqrt_le_sqrt (by exact_mod_cast hmn))
  have hlo : (Chebyshev.theta n - Chebyshev.theta m) / (Real.sqrt n - 1) ≤
      sigmaHalfBlock m n := by
    rw [← sum_logPrime_Ioc hmn, sigmaHalfBlock, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hpm : m < p := (Finset.mem_Ioc.mp hp).1
    have hpn : p ≤ n := (Finset.mem_Ioc.mp hp).2
    have hps : 1 < Real.sqrt (p : ℝ) :=
      lt_of_lt_of_le hms (Real.sqrt_le_sqrt (by exact_mod_cast hpm.le))
    exact div_le_div_of_nonneg_left (logPrime_nonneg p) (sub_pos.mpr hps)
      (sub_le_sub_right (Real.sqrt_le_sqrt (by exact_mod_cast hpn)) 1)
  have hhi : sigmaHalfBlock m n ≤
      (Chebyshev.theta n - Chebyshev.theta m) / (Real.sqrt m - 1) := by
    rw [← sum_logPrime_Ioc hmn, sigmaHalfBlock, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hpm : m < p := (Finset.mem_Ioc.mp hp).1
    exact div_le_div_of_nonneg_left (logPrime_nonneg p) (sub_pos.mpr hms)
      (sub_le_sub_right (Real.sqrt_le_sqrt (by exact_mod_cast hpm.le)) 1)
  constructor
  · exact (div_le_div_of_nonneg_right (sub_le_sub hnl hmu) (sub_nonneg.mpr hns.le)).trans hlo
  · exact hhi.trans (div_le_div_of_nonneg_right (sub_le_sub hnu hml)
      (sub_nonneg.mpr hms.le))

theorem selected_sigma1_half_from_prefixes
    {lm um ln un : ℝ} (hml : lm ≤ Chebyshev.theta 2000)
    (hmu : Chebyshev.theta 2000 ≤ um) (hnl : ln ≤ Chebyshev.theta 2100)
    (hnu : Chebyshev.theta 2100 ≤ un)
    (hlo : (10677 / 100 : ℝ) ≤ ln - um) (hhi : un - lm ≤ (10679 / 100 : ℝ)) :
    (119 / 50 : ℝ) ≤ sigma1Block (1 / 2) 2000 2100 ∧
      sigma1Block (1 / 2) 2000 2100 ≤ (49 / 20 : ℝ) := by
  rw [sigma1_half_eq]
  have h := sigmaHalf_from_theta_enclosures (m := 2000) (n := 2100)
    (by norm_num) (by norm_num) hml hmu hnl hnu
  have hm0 : 0 < Real.sqrt (2000 : ℝ) - 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2000 by norm_num),
      Real.sqrt_nonneg (2000 : ℝ)]
  have hn0 : 0 < Real.sqrt (2100 : ℝ) - 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2100 by norm_num),
      Real.sqrt_nonneg (2100 : ℝ)]
  constructor
  · apply le_trans ((le_div_iff₀ hn0).2 ?_) h.1
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2100 by norm_num)
    nlinarith [Real.sqrt_nonneg (2100 : ℝ)]
  · apply le_trans h.2 ((div_le_iff₀ hm0).2 ?_)
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2000 by norm_num)
    nlinarith [Real.sqrt_nonneg (2000 : ℝ)]

theorem sqrt_2000_bounds :
    (447213 / 10000 : ℝ) ≤ Real.sqrt 2000 ∧ Real.sqrt 2000 ≤ (447214 / 10000 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2000 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (2000 : ℝ)]

theorem sqrt_2100_bounds :
    (458257 / 10000 : ℝ) ≤ Real.sqrt 2100 ∧ Real.sqrt 2100 ≤ (458258 / 10000 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2100 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg (2100 : ℝ)]

theorem publishedSigmaLower_le {theta0 : ℝ}
    (htl : 193983 / 100 ≤ theta0) (htu : theta0 ≤ 193985 / 100) :
    publishedSigmaLower theta0 ≤ (152 / 100 : ℝ) := by
  have hE : 2000 - theta0 ≤ (6017 / 100 : ℝ) := by linarith
  have hp := mul_le_mul hE inv_sqrt_2000_bounds.2
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2000) (by norm_num : (0 : ℝ) ≤ 6017 / 100)
  unfold publishedSigmaLower
  simp only [div_eq_mul_inv] at hp ⊢
  linarith [sqrt_2100_bounds.2, sqrt_2000_bounds.1, log_ratio_bounds.1]

theorem publishedSigmaUpper_ge {theta0 : ℝ}
    (htl : 193983 / 100 ≤ theta0) (htu : theta0 ≤ 193985 / 100) :
    (362 / 100 : ℝ) ≤ publishedSigmaUpper theta0 := by
  have ha0 : 0 < Real.sqrt (2000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hd : 0 < Real.sqrt (2000 : ℝ) - 1 := by linarith [sqrt_2000_bounds.1]
  have hI : (22086 / 10000 : ℝ) ≤ 2 * (Real.sqrt 2100 - Real.sqrt 2000) := by
    linarith [sqrt_2100_bounds.1, sqrt_2000_bounds.2]
  have hp := mul_le_mul sqrt_2000_bounds.1 hI (by norm_num : (0 : ℝ) ≤ 22086 / 10000)
    (Real.sqrt_nonneg (2000 : ℝ))
  have heq : publishedSigmaUpper theta0 =
      (Real.sqrt 2000 * (2 * (Real.sqrt 2100 - Real.sqrt 2000)) + (2000 - theta0)) /
        (Real.sqrt 2000 - 1) := by
    dsimp [publishedSigmaUpper]
    field_simp
    <;> ring
  rw [heq]
  apply (le_div_iff₀ hd).2
  nlinarith [sqrt_2000_bounds.2]

theorem sigma_budget_strict_and_width {theta0 : ℝ}
    (htl : 193983 / 100 ≤ theta0) (htu : theta0 ≤ 193985 / 100) :
    publishedSigmaLower theta0 < (119 / 50 : ℝ) ∧
      (49 / 20 : ℝ) < publishedSigmaUpper theta0 ∧
      100 * ((49 / 20 : ℝ) - 119 / 50) <
        4 * (publishedSigmaUpper theta0 - publishedSigmaLower theta0) := by
  have hl := publishedSigmaLower_le htl htu
  have hu := publishedSigmaUpper_ge htl htu
  constructor
  · linarith
  constructor <;> linarith

theorem source_sqrt_inv_integral :
    (∫ t : ℝ in (2000 : ℝ)..2100, 1 / Real.sqrt t) =
      2 * (Real.sqrt 2100 - Real.sqrt 2000) := by
  have hp := integral_rpow (a := (2000 : ℝ)) (b := (2100 : ℝ))
    (r := (-(1 / 2) : ℝ)) (Or.inl (by norm_num))
  norm_num at hp
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hp
  have heq : (∫ t : ℝ in (2000 : ℝ)..2100, 1 / Real.sqrt t) =
      ∫ t : ℝ in (2000 : ℝ)..2100, t ^ (-(1 / 2) : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (show (2000 : ℝ) ≤ 2100 by norm_num)] at ht
      linarith [ht.1]
    exact (inv_sqrt_rpow ht0).symm
  rw [heq, hp]
  ring

theorem source_half_lower_integral :
    (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / Real.sqrt t)) =
      2 * (Real.sqrt 2100 - Real.sqrt 2000) - Real.log (21 / 20) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc (2000 : ℝ) 2100 := by
    norm_num [Set.uIcc_of_le (show (2000 : ℝ) ≤ 2100 by norm_num)]
  have hpos : ∀ t ∈ Set.uIcc (2000 : ℝ) 2100, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (show (2000 : ℝ) ≤ 2100 by norm_num)] at ht
    linarith [ht.1]
  have hpoint : ∀ t ∈ Set.uIcc (2000 : ℝ) 2100,
      (1 - 1 / Real.sqrt t) * (1 / Real.sqrt t) = 1 / Real.sqrt t - 1 / t := by
    intro t ht
    have ht0 := hpos t ht
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    field_simp
    nlinarith [Real.sq_sqrt ht0.le]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt t) volume 2000 2100 :=
    intervalIntegral.intervalIntegrable_one_div
      (fun t ht => (Real.sqrt_pos.2 (hpos t ht)).ne') Real.continuous_sqrt.continuousOn
  have hj : IntervalIntegrable (fun t : ℝ => 1 / t) volume 2000 2100 :=
    intervalIntegral.intervalIntegrable_one_div
      (fun t ht => (hpos t ht).ne') continuousOn_id
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_sub hi hj,
    source_sqrt_inv_integral, integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem published_sigma_lower_is_source_budget (theta0 : ℝ) :
    (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / Real.sqrt t)) +
      (2000 - theta0 - 2 * Real.sqrt 2000) * (1 / Real.sqrt 2000) =
        publishedSigmaLower theta0 := by
  rw [source_half_lower_integral]
  have hs0 : 0 < Real.sqrt (2000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have heq : (2000 - theta0 - 2 * Real.sqrt (2000 : ℝ)) * (1 / Real.sqrt 2000) =
      (2000 - theta0) / Real.sqrt 2000 - 2 := by
    field_simp
    <;> ring
  rw [heq]
  dsimp [publishedSigmaLower]
  ring

theorem published_sigma_upper_is_source_budget (theta0 : ℝ) :
    (Real.sqrt 2000 / (Real.sqrt 2000 - 1)) *
      ((∫ t : ℝ in (2000 : ℝ)..2100, 1 / Real.sqrt t) +
        (2000 - theta0) * (1 / Real.sqrt 2000)) = publishedSigmaUpper theta0 := by
  rw [source_sqrt_inv_integral]
  dsimp [publishedSigmaUpper]
  ring

end ButheRepair.LichtmanPomerance

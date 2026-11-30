/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reusing signed theta prefixes in a Lichtman–Pomerance weighted consumer

Source: Lichtman–Pomerance, author version dated September 25, 2017,
section 4.1 and Lemma 4.1 (PDF pp.15–16).  We select its weight f(t)=1/t
on [2000,2100]. This is a concrete instance of the paper's weighted prime
sum, not a claim to reproduce its two large smooth-number counts.
-/
namespace ButheRepair.LichtmanPomerance
open Real Finset

noncomputable def logPrime (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- The actual sum over primes in the half-open interval (m,n]. -/
noncomputable def weightedLogPrimeSum (m n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc m n, logPrime p / (p : ℝ)

/-- Published Lemma4.1 upper budget after evaluating the elementary integral. -/
noncomputable def publishedUpper (theta0 : ℝ) : ℝ :=
  Real.log (21 / 20) + (2000 - theta0) / 2000

/-- Published Lemma4.1 lower budget after evaluating both elementary integrals. -/
noncomputable def publishedLower (theta0 : ℝ) : ℝ :=
  Real.log (21 / 20) + (2000 - theta0) / 2000 -
    4 / Real.sqrt 2000 + 2 / Real.sqrt 2100

noncomputable def newLower : ℝ := 1271 / 25000
noncomputable def newUpper : ℝ := 267 / 5000

theorem logPrime_nonneg (n : ℕ) : 0 ≤ logPrime n := by
  unfold logPrime
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

theorem sum_logPrime_Ioc {m n : ℕ} (hmn : m ≤ n) :
    (∑ p ∈ Finset.Ioc m n, logPrime p) = Chebyshev.theta n - Chebyshev.theta m := by
  have h := Finset.sum_Ico_eq_sub (fun p : ℕ => logPrime p) (Nat.succ_le_succ hmn)
  simpa [logPrime, Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
    Finset.sum_filter, Finset.Ico_add_one_add_one_eq_Ioc] using h

theorem weighted_lower {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (Chebyshev.theta n - Chebyshev.theta m) / (n : ℝ) ≤ weightedLogPrimeSum m n := by
  rw [← sum_logPrime_Ioc hmn, weightedLogPrimeSum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hpm : m < p := (Finset.mem_Ioc.mp hp).1
  have hpn : p ≤ n := (Finset.mem_Ioc.mp hp).2
  exact div_le_div_of_nonneg_left (logPrime_nonneg p)
    (by exact_mod_cast Nat.lt_trans hm hpm) (by exact_mod_cast hpn)

theorem weighted_upper {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    weightedLogPrimeSum m n ≤ (Chebyshev.theta n - Chebyshev.theta m) / (m : ℝ) := by
  rw [← sum_logPrime_Ioc hmn, weightedLogPrimeSum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have hpm : m < p := (Finset.mem_Ioc.mp hp).1
  exact div_le_div_of_nonneg_left (logPrime_nonneg p)
    (by exact_mod_cast hm) (by exact_mod_cast hpm.le)

/-- All four signed endpoints are retained; neither sign is discarded. -/
theorem weighted_from_theta_enclosures {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {lm um ln un : ℝ} (hml : lm ≤ Chebyshev.theta m) (hmu : Chebyshev.theta m ≤ um)
    (hnl : ln ≤ Chebyshev.theta n) (hnu : Chebyshev.theta n ≤ un) :
    (ln - um) / (n : ℝ) ≤ weightedLogPrimeSum m n ∧
      weightedLogPrimeSum m n ≤ (un - lm) / (m : ℝ) := by
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (sub_le_sub hnl hmu) hn0)
      (weighted_lower hm hmn)
  · exact le_trans (weighted_upper hm hmn)
      (div_le_div_of_nonneg_right (sub_le_sub hnu hml) hm0)

theorem selected_weighted_from_prefixes
    {lm um ln un : ℝ} (hml : lm ≤ Chebyshev.theta 2000)
    (hmu : Chebyshev.theta 2000 ≤ um) (hnl : ln ≤ Chebyshev.theta 2100)
    (hnu : Chebyshev.theta 2100 ≤ un)
    (hlo : (1271 / 25000 : ℝ) * 2100 ≤ ln - um)
    (hhi : un - lm ≤ (267 / 5000 : ℝ) * 2000) :
    newLower ≤ weightedLogPrimeSum 2000 2100 ∧
      weightedLogPrimeSum 2000 2100 ≤ newUpper := by
  have h := weighted_from_theta_enclosures (m := 2000) (n := 2100)
    (by norm_num) (by norm_num) hml hmu hnl hnu
  norm_num at h
  constructor
  · dsimp [newLower]
    linarith [h.1]
  · dsimp [newUpper]
    linarith [h.2]

theorem log_ratio_bounds :
    (48790 / 1000000 : ℝ) ≤ Real.log (21 / 20) ∧
      Real.log (21 / 20) ≤ (48791 / 1000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 21) (by norm_num) 5
  rw [show (1 : ℝ) - 1 / 21 = (21 / 20 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  rcases abs_le.mp h with ⟨hl, hu⟩
  constructor <;> linarith

theorem inv_sqrt_2000_bounds :
    (223606 / 10000000 : ℝ) ≤ 1 / Real.sqrt 2000 ∧
      1 / Real.sqrt 2000 ≤ (223607 / 10000000 : ℝ) := by
  have hs0 : 0 < Real.sqrt (2000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2000 by norm_num)
  constructor
  · apply (le_div_iff₀ hs0).2
    nlinarith [Real.sqrt_nonneg (2000 : ℝ)]
  · apply (div_le_iff₀ hs0).2
    nlinarith [Real.sqrt_nonneg (2000 : ℝ)]

theorem inv_sqrt_2100_bounds :
    (218217 / 10000000 : ℝ) ≤ 1 / Real.sqrt 2100 ∧
      1 / Real.sqrt 2100 ≤ (218218 / 10000000 : ℝ) := by
  have hs0 : 0 < Real.sqrt (2100 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2100 by norm_num)
  constructor
  · apply (le_div_iff₀ hs0).2
    nlinarith [Real.sqrt_nonneg (2100 : ℝ)]
  · apply (div_le_iff₀ hs0).2
    nlinarith [Real.sqrt_nonneg (2100 : ℝ)]

theorem published_upper_lower_bound {theta0 : ℝ} (ht : theta0 ≤ 193985 / 100) :
    (7886 / 100000 : ℝ) ≤ publishedUpper theta0 := by
  unfold publishedUpper
  linarith [log_ratio_bounds.1]

theorem published_lower_upper_bound {theta0 : ℝ} (ht : 193983 / 100 ≤ theta0) :
    publishedLower theta0 ≤ (3308 / 100000 : ℝ) := by
  unfold publishedLower
  have hl := log_ratio_bounds.2
  have hm := inv_sqrt_2000_bounds.1
  have hn := inv_sqrt_2100_bounds.2
  simp only [div_eq_mul_inv] at *
  linarith

/-- The certified new enclosure is strictly contained in the published budget. -/
theorem strict_budget_improvement {theta0 : ℝ}
    (htl : 193983 / 100 ≤ theta0) (htu : theta0 ≤ 193985 / 100) :
    publishedLower theta0 < newLower ∧ newUpper < publishedUpper theta0 := by
  have hl := published_lower_upper_bound htl
  have hu := published_upper_lower_bound htu
  constructor
  · dsimp [newLower]
    linarith
  · dsimp [newUpper]
    linarith

/-- More than94 percent reduction of this selected interval's enclosure width. -/
theorem width_reduction_over_94_percent {theta0 : ℝ}
    (htl : 193983 / 100 ≤ theta0) (htu : theta0 ≤ 193985 / 100) :
    100 * (newUpper - newLower) <
      6 * (publishedUpper theta0 - publishedLower theta0) := by
  have hl := published_lower_upper_bound htl
  have hu := published_upper_lower_bound htu
  dsimp [newUpper, newLower]
  linarith

end ButheRepair.LichtmanPomerance

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheAnalyticTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Lee--Nosal finite theta bridge using the separate valid global psi input.
The refuted theta claim, Table1 and equation6.2 are absent from this module. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set Finset
namespace ButheRepair.Lee
open ButheRepair.Analytic

noncomputable def coefficient (x : ℝ) : ℝ :=
  log x * (log x - log (log x)) / (8 * Real.pi)

/-- Tangent-line bound for log, yielding monotonicity of L(L-log L) above1. -/
theorem log_product_lower {A B L : ℝ} (hA : 1 ≤ A) (hL : A ≤ L)
    (hAB : log A ≤ B) (hB : B ≤ 2 * A - 1) :
    A * (A - B) ≤ L * (L - log L) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hL0 : 0 < L := hA0.trans_le hL
  have tangent := log_le_sub_one_of_pos (div_pos hL0 hA0)
  rw [log_div hL0.ne' hA0.ne'] at tangent
  have scaled := mul_le_mul_of_nonneg_left tangent hA0.le
  have hid : A * (L / A - 1) = L - A := by field_simp
  rw [hid] at scaled
  have hlog : A * log L ≤ A * B + L - A := by
    nlinarith only [scaled, mul_le_mul_of_nonneg_left hAB hA0.le]
  have hm := mul_le_mul_of_nonneg_left hlog hL0.le
  have hpoly : 0 ≤ (L - A) * ((A - 1) * (L - A) + A * (2 * A - B - 1)) := by
    apply mul_nonneg (sub_nonneg.mpr hL)
    apply add_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hL)
    · exact mul_nonneg hA0.le (by linarith only [hB])
  have hf : A * (A * (A - B)) ≤ A * (L * (L - log L)) := by
    nlinarith only [hm, hpoly]
  exact le_of_mul_le_mul_left hf hA0

noncomputable def expSmallUpper (r : ℝ) : ℝ :=
  (∑ m ∈ range 10, r^m / (m.factorial : ℝ)) + r^10 * 11 / 36288000

theorem exp_small_upper {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    exp r ≤ expSmallUpper r := by
  have h := Real.exp_bound' hr0 hr1 (n := 10) (by decide)
  norm_num [expSmallUpper] at h ⊢
  exact h

theorem exp_nat_upper (n : ℕ) : exp (n : ℝ) ≤ (2.7182818286 : ℝ)^n := by
  have h := pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_d9.le n
  rw [← exp_nat_mul] at h
  simpa only [mul_one] using h

theorem log_lower_numeric {N r : ℝ} (hN : 0 < N) (n : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcalc : (2.7182818286 : ℝ)^n * expSmallUpper r ≤ N) :
    (n : ℝ) + r ≤ log N := by
  apply (le_log_iff_exp_le hN).mpr
  rw [exp_add]
  exact (mul_le_mul (exp_nat_upper n) (exp_small_upper hr0 hr1)
    (exp_nonneg _) (by positivity)).trans hcalc

/-- All-real theta envelope sufficient for the Lee--Nosal target above12000. -/
theorem theta_abs_12000 (global : GlobalPsiBand) {x : ℝ}
    (hx : 12000 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |Chebyshev.theta x - x| ≤ (1307 / 500 : ℝ) * sqrt x := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have lo3 : 11 < root x 3 := (lt_root_iff hx0 (by norm_num) (by decide)).mpr
    (by norm_num; linarith only [hx])
  have h32 := root_antitone hx1 (m := 2) (n := 3) (by decide) (by decide)
  have hi2 : root x 2 ≤ (10 : ℝ)^19 :=
    (root_le_iff hx0 (by positivity) (by decide)).mpr (by norm_num at hX ⊢; linarith only [hX])
  have g0 := abs_le.mp (global x (by linarith only [hx]) hX)
  have g2 := abs_le.mp (global (root x 2) (lo3.trans_le h32) hi2)
  have g3 := abs_le.mp (global (root x 3) lo3 (h32.trans hi2))
  rw [sqrt_root hx0 (by decide)] at g2 g3
  norm_num only [Nat.reduceMul, root_two] at g2 g3
  have hlog4 : log 4 + 4 ≤ (11 / 2 : ℝ) := by
    have he : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    rw [he]
    linarith only [log_two_lt_d9]
  have g5 := (Chebyshev.psi_le_const_mul_self (root_nonneg hx0 5)).trans
    (mul_le_mul_of_nonneg_right hlog4 (root_nonneg hx0 5))
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  change Chebyshev.psi x - Chebyshev.theta x ≤
    Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) + Chebyshev.psi (root x 5) at cp
  rw [root_two] at cp
  have h3 := root_ratio_le hx0 (q := 239 / 50) (by norm_num) (k := 3) (by decide)
    ((show (239 / 50 : ℝ)^(2 * 3) ≤ 12000 by norm_num).trans hx)
  have h4 := root_ratio_le hx0 (q := 323 / 100) (by norm_num) (k := 4) (by decide)
    ((show (323 / 100 : ℝ)^(2 * 4) ≤ 12000 by norm_num).trans hx)
  have h5 := root_ratio_le hx0 (q := 51 / 20) (by norm_num) (k := 5) (by decide)
    ((show (51 / 20 : ℝ)^(2 * 5) ≤ 12000 by norm_num).trans hx)
  have h6 := root_ratio_le hx0 (q := 109 / 50) (by norm_num) (k := 6) (by decide)
    ((show (109 / 50 : ℝ)^(2 * 6) ≤ 12000 by norm_num).trans hx)
  norm_num at h3 h4 h5 h6
  apply abs_le.mpr
  constructor
  · linarith only [g0.2, g2.1, g3.1, g5, cp, h3, h4, h5, h6, sqrt_nonneg x]
  · linarith only [g0.1, Chebyshev.theta_le_psi x, sqrt_nonneg x]

/-- A reusable sufficient scalar contract for the logarithmic envelope. -/
theorem coefficient_lower {A B c x : ℝ} (hA : 1 ≤ A) (hx : 0 < x)
    (hL : A ≤ log x) (hAB : log A ≤ B) (hB : B ≤ 2 * A - 1)
    (hc : 0 ≤ c) (hcalc : c * (8 * (3927 / 1250 : ℝ)) ≤ A * (A - B)) :
    c ≤ coefficient x := by
  have hp : Real.pi ≤ (3927 / 1250 : ℝ) := by linarith only [pi_lt_d4]
  have hscalar := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0 : ℝ) ≤ 8)) hc).trans hcalc
  exact (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) pi_pos)).mpr
    (hscalar.trans (log_product_lower hA hL hAB hB))


theorem log_upper_numeric {A r : ℝ} (hA : 0 < A) (hr : 0 ≤ r)
    (hcalc : A ≤ (2.7182818283 : ℝ)^2 * (1 + r + r^2 / 2)) :
    log A ≤ 2 + r := by
  apply (log_le_iff_le_exp hA).mpr
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 2
  rw [← exp_nat_mul] at he
  have he2 : (2.7182818283 : ℝ)^2 ≤ exp 2 := by
    simpa only [Nat.cast_ofNat, mul_one] using he
  exact hcalc.trans ((mul_le_mul he2 (quadratic_le_exp_of_nonneg hr)
    (by positivity) (exp_nonneg _)).trans_eq (exp_add 2 r).symm)

theorem coefficient_2657 {x : ℝ} (hx : 2657 ≤ x) :
    (179 / 100 : ℝ) ≤ coefficient x := by
  have hlo : (197 / 25 : ℝ) ≤ log (2657 : ℝ) := by
    have h := log_lower_numeric (N := 2657) (r := 22 / 25) (by norm_num) 7
      (by norm_num) (by norm_num)
      (by norm_num [expSmallUpper, Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog : log (197 / 25 : ℝ) ≤ (207 / 100 : ℝ) := by
    have h := log_upper_numeric (A := 197 / 25) (r := 7 / 100) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    exact h
  exact coefficient_lower (A := 197 / 25) (B := 207 / 100) (by norm_num)
    (by linarith only [hx])
    (hlo.trans (log_le_log (by norm_num) hx)) hlog (by norm_num)
    (by norm_num) (by norm_num)

theorem coefficient_3000 {x : ℝ} (hx : 3000 ≤ x) :
    (91 / 50 : ℝ) ≤ coefficient x := by
  have hlo : (8 : ℝ) ≤ log (3000 : ℝ) := by
    have h := log_lower_numeric (N := 3000) (r := 0) (by norm_num) 8
      (by norm_num) (by norm_num)
      (by norm_num [expSmallUpper, Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog : log (8 : ℝ) ≤ (21 / 10 : ℝ) := by
    have h := log_upper_numeric (A := 8) (r := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    exact h
  exact coefficient_lower (A := 8) (B := 21 / 10) (by norm_num)
    (by linarith only [hx])
    (hlo.trans (log_le_log (by norm_num) hx)) hlog (by norm_num)
    (by norm_num) (by norm_num)

theorem coefficient_3200 {x : ℝ} (hx : 3200 ≤ x) :
    (19 / 10 : ℝ) ≤ coefficient x := by
  have hlo : (807 / 100 : ℝ) ≤ log (3200 : ℝ) := by
    have h := log_lower_numeric (N := 3200) (r := 7 / 100) (by norm_num) 8
      (by norm_num) (by norm_num)
      (by norm_num [expSmallUpper, Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog : log (807 / 100 : ℝ) ≤ (209 / 100 : ℝ) := by
    have h := log_upper_numeric (A := 807 / 100) (r := 9 / 100) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    exact h
  exact coefficient_lower (A := 807 / 100) (B := 209 / 100) (by norm_num)
    (by linarith only [hx])
    (hlo.trans (log_le_log (by norm_num) hx)) hlog (by norm_num)
    (by norm_num) (by norm_num)

theorem coefficient_3400 {x : ℝ} (hx : 3400 ≤ x) :
    (39 / 20 : ℝ) ≤ coefficient x := by
  have hlo : (813 / 100 : ℝ) ≤ log (3400 : ℝ) := by
    have h := log_lower_numeric (N := 3400) (r := 13 / 100) (by norm_num) 8
      (by norm_num) (by norm_num)
      (by norm_num [expSmallUpper, Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog : log (813 / 100 : ℝ) ≤ (21 / 10 : ℝ) := by
    have h := log_upper_numeric (A := 813 / 100) (r := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    exact h
  exact coefficient_lower (A := 813 / 100) (B := 21 / 10) (by norm_num)
    (by linarith only [hx])
    (hlo.trans (log_le_log (by norm_num) hx)) hlog (by norm_num)
    (by norm_num) (by norm_num)

theorem coefficient_12000 {x : ℝ} (hx : 12000 ≤ x) :
    (1307 / 500 : ℝ) ≤ coefficient x := by
  have hlo : (939 / 100 : ℝ) ≤ log (12000 : ℝ) := by
    have h := log_lower_numeric (N := 12000) (r := 39 / 100) (by norm_num) 9
      (by norm_num) (by norm_num)
      (by norm_num [expSmallUpper, Finset.sum_range_succ])
    norm_num at h ⊢
    exact h
  have hlog : log (939 / 100 : ℝ) ≤ (9 / 4 : ℝ) := by
    have h := log_upper_numeric (A := 939 / 100) (r := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h ⊢
    exact h
  exact coefficient_lower (A := 939 / 100) (B := 9 / 4) (by norm_num)
    (by linarith only [hx])
    (hlo.trans (log_le_log (by norm_num) hx)) hlog (by norm_num)
    (by norm_num) (by norm_num)

/-- The exact small finite input. These four clauses are to be supplied by the
actual source-linked prime-prefix computation, not postulated as new facts. -/
def FiniteLeeInput : Prop :=
  (∀ x : ℝ, 2657 ≤ x → x < 3000 →
    |Chebyshev.theta x - x| ≤ (179 / 100 : ℝ) * sqrt x) ∧
  (∀ x : ℝ, 3000 ≤ x → x < 3200 →
    |Chebyshev.theta x - x| ≤ (91 / 50 : ℝ) * sqrt x) ∧
  (∀ x : ℝ, 3200 ≤ x → x < 3400 →
    |Chebyshev.theta x - x| ≤ (19 / 10 : ℝ) * sqrt x) ∧
  (∀ x : ℝ, 3400 ≤ x → x ≤ 12000 →
    |Chebyshev.theta x - x| ≤ (39 / 20 : ℝ) * sqrt x)

/-- Repaired complete finite bridge for Lee--Nosal Theorem1.2, equation(3).
The only high-range numerical input is globalpsi.94. NoTable1/eq6.2/theta1.95 input. -/
theorem finite_bridge (finite : FiniteLeeInput) (global : GlobalPsiBand)
    {x : ℝ} (hx : 2657 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    |Chebyshev.theta x - x| ≤
      sqrt x * log x * (log x - log (log x)) / (8 * Real.pi) := by
  suffices |Chebyshev.theta x - x| ≤ coefficient x * sqrt x by
    simpa only [coefficient, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using this
  by_cases high : 12000 ≤ x
  · exact (theta_abs_12000 global high hX).trans
      (mul_le_mul_of_nonneg_right (coefficient_12000 high) (sqrt_nonneg x))
  · by_cases third : 3400 ≤ x
    · exact (finite.2.2.2 x third (le_of_lt (lt_of_not_ge high))).trans
        (mul_le_mul_of_nonneg_right (coefficient_3400 third) (sqrt_nonneg x))
    · by_cases second : 3200 ≤ x
      · exact (finite.2.2.1 x second (lt_of_not_ge third)).trans
          (mul_le_mul_of_nonneg_right (coefficient_3200 second) (sqrt_nonneg x))
      · by_cases first : 3000 ≤ x
        · exact (finite.2.1 x first (lt_of_not_ge second)).trans
            (mul_le_mul_of_nonneg_right (coefficient_3000 first) (sqrt_nonneg x))
        · exact (finite.1 x hx (lt_of_not_ge first)).trans
            (mul_le_mul_of_nonneg_right (coefficient_2657 hx) (sqrt_nonneg x))

#print axioms log_product_lower
#print axioms theta_abs_12000
#print axioms finite_bridge
end ButheRepair.Lee

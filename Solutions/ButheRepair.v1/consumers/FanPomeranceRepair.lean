/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Vocabulary.PrimeThetaEvents

/-!
# Sufficient repaired Büthe inputs for the Fan–Pomerance iteration

Source: Fan–Pomerance, JNT 254 (2024), pp. 182–183, equations (19)–(23).
The published proof invokes a false 1.95 left-limit estimate at prime 1427.
A true coefficient 2.1 left-limit envelope suffices for its numerical iteration.
The separate small-u/base, Buchstab recurrence and large-u roots are explicit;
these algebraic lemmas do not prove those external mathematical inputs.
-/
namespace ButheRepair.FanPomerance
open Real Finset

noncomputable def baseCoefficient : ℝ := 57163 / 100000
noncomputable def finalCoefficient : ℝ := 3 / 5
noncomputable def factorCap : ℝ := 104 / 103

theorem five_factor_numeric : baseCoefficient * factorCap ^ 5 < finalCoefficient := by
  norm_num [baseCoefficient, factorCap, finalCoefficient]

theorem log_1000_lower : (69 / 10 : ℝ) < Real.log 1000 := by
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  have h10 := Real.log_ten_eq
  have heq : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

theorem log_lower {q : ℝ} (hq : 1000 ≤ q) : (69 / 10 : ℝ) < Real.log q := by
  exact lt_of_lt_of_le log_1000_lower (Real.log_le_log (by norm_num) hq)

theorem sqrt_lower {q : ℝ} (hq : 1000 ≤ q) : (158 / 5 : ℝ) < Real.sqrt q := by
  have hq0 : 0 ≤ q := by linarith
  have hsq := Real.sq_sqrt hq0
  have hs0 := Real.sqrt_nonneg q
  nlinarith

theorem sqrt_log_lower {q : ℝ} (hq : 1000 ≤ q) :
    (218 : ℝ) < Real.sqrt q * Real.log q := by
  calc
    (218 : ℝ) < (158 / 5) * (69 / 10) := by norm_num
    _ < Real.sqrt q * Real.log q :=
      mul_lt_mul (sqrt_lower hq) (log_lower hq).le (by norm_num) (Real.sqrt_nonneg q)

/-- Backward contract: the weakened deficit envelope needed by this consumer. -/
theorem epsilon_from_deficit {q δ ε : ℝ} (hq : 1000 ≤ q)
    (hδ : δ ≤ (21 / 10) * Real.sqrt q)
    (hε : ε ≤ δ / (q * (Real.log q) ^ 2)) :
    ε ≤ (21 / 10) / (Real.sqrt q * (Real.log q) ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := by linarith [log_lower hq]
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  calc
    ε ≤ δ / (q * (Real.log q) ^ 2) := hε
    _ ≤ ((21 / 10) * Real.sqrt q) / (q * (Real.log q) ^ 2) :=
      div_le_div_of_nonneg_right hδ (mul_nonneg hq0.le (sq_nonneg _))
    _ = (21 / 10) / (Real.sqrt q * (Real.log q) ^ 2) := by
      apply (div_eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero _ hl.ne'))
        (mul_ne_zero hs.ne' (pow_ne_zero _ hl.ne'))).2
      nlinarith [Real.sq_sqrt hq0.le]

theorem factor_from_envelope {q ε : ℝ} (hq : 1000 ≤ q)
    (hε : ε ≤ (21 / 10) / (Real.sqrt q * (Real.log q) ^ 2)) :
    1 + ε * Real.log q < factorCap := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := by linarith [log_lower hq]
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hm := mul_le_mul_of_nonneg_right hε hl.le
  have heq : ((21 / 10) / (Real.sqrt q * (Real.log q) ^ 2)) * Real.log q =
      (21 / 10) / (Real.sqrt q * Real.log q) := by
    field_simp
  rw [heq] at hm
  have hfrac : (21 / 10 : ℝ) / (Real.sqrt q * Real.log q) < 1 / 103 := by
    apply (div_lt_iff₀ (mul_pos hs hl)).2
    linarith [sqrt_log_lower hq]
  unfold factorCap
  linarith

/-- The numerical statement in the paper's equation (23). -/
theorem equation_23_from_factor {r : ℝ} (hr : 0 ≤ r) (hcap : r ≤ factorCap) :
    baseCoefficient * r ^ 5 < finalCoefficient := by
  have hp := pow_le_pow_left₀ hr hcap 5
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hp (by norm_num [baseCoefficient])) five_factor_numeric

/-- For every prime at least 1000, a coefficient 2.1 left-limit bound is sufficient. -/
theorem equation_23_from_left_deficit {q : ℕ} {ε : ℝ} (hq : 1000 ≤ q)
    (hδ : (q : ℝ) - IEANTN.primeThetaLeft q ≤ (21 / 10) * Real.sqrt q)
    (hε : ε ≤ ((q : ℝ) - IEANTN.primeThetaLeft q) / ((q : ℝ) * (Real.log q) ^ 2))
    (hfactor : 0 ≤ 1 + ε * Real.log q) :
    baseCoefficient * (1 + ε * Real.log q) ^ 5 < finalCoefficient := by
  have hqR : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  exact equation_23_from_factor hfactor
    (factor_from_envelope hqR (epsilon_from_deficit hqR hδ hε)).le

/-- Five recurrence steps are proved, rather than replaced by one unproved output. -/
theorem iterated_bound (a : ℕ → ℝ) (c r : ℝ) (hr : 0 ≤ r) (n : ℕ)
    (hbase : a 0 ≤ c) (hstep : ∀ k < n, a (k + 1) ≤ a k * r) :
    a n ≤ c * r ^ n := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hprevious : ∀ k < n, a (k + 1) ≤ a k * r :=
      fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self n))
    calc
      a (n + 1) ≤ a n * r := hstep n (Nat.lt_succ_self n)
      _ ≤ (c * r ^ n) * r := mul_le_mul_of_nonneg_right (ih hprevious) hr
      _ = c * r ^ (n + 1) := by rw [pow_succ]; ring

theorem five_steps_below_final (a : ℕ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hcap : r ≤ factorCap) (hbase : a 0 ≤ baseCoefficient)
    (hstep : ∀ k < 5, a (k + 1) ≤ a k * r) : a 5 < finalCoefficient := by
  exact lt_of_le_of_lt (iterated_bound a baseCoefficient r hr 5 hbase hstep)
    (equation_23_from_factor hr hcap)

end ButheRepair.FanPomerance

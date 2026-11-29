/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import ThetaTransport

noncomputable section
namespace RHFrontier.FinitePopulationLocal
open Real

def SafeTheta : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (10 : ℝ)^19 →
  (60825 / 1000000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
    x - Chebyshev.theta x ≤ (1940785 / 1000000 : ℝ) * sqrt x

def endpoint (x : ℝ) : ℝ := x + sqrt x * (log x + 377 / 200)

theorem scalar_margin {s L : ℝ} (hs : 100000 ≤ s) (hL : 0 ≤ L) (hLhi : L ≤ 162) :
    ((377 / 200 : ℝ) - 1940785 / 1000000 + 60825 / 1000000) * s >
      (1940785 / 1000000 : ℝ) * (L + 377 / 200) / 2 +
        L + (L + 377 / 200) + (L + 377 / 200) / s := by
  have hs0 : 0 < s := by linarith
  have hf0 : 0 ≤ L + (377 / 200 : ℝ) := by linarith
  have hfhi : L + (377 / 200 : ℝ) ≤ 164 := by linarith
  have hdiv : (L + (377 / 200 : ℝ)) / s ≤ 1 :=
    (div_le_one hs0).2 (by linarith)
  have hprod : (1940785 / 1000000 : ℝ) * (L + 377 / 200) / 2 ≤ 164 := by
    nlinarith
  have hbase : (504 : ℝ) ≤
      ((377 / 200 : ℝ) - 1940785 / 1000000 + 60825 / 1000000) * s := by
    nlinarith
  linarith

theorem geometry {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hxhi : x ≤ (10 : ℝ)^18) :
    0 < x ∧ 100000 ≤ sqrt x ∧ 0 ≤ log x ∧ log x ≤ 162 ∧
      x < endpoint x ∧ endpoint x ≤ (10 : ℝ)^19 ∧
      sqrt (endpoint x) ≤ sqrt x + (log x + 377 / 200) / 2 ∧
      log (endpoint x) ≤ log x + (log x + 377 / 200) / sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hs0 : 0 < sqrt x := sqrt_pos.2 hx0
  have hs2 : (sqrt x)^2 = x := sq_sqrt hx0.le
  have hs : 100000 ≤ sqrt x := by
    have hp : (100000 : ℝ)^2 ≤ x := by norm_num at hx ⊢; exact hx
    exact le_sqrt_of_sq_le hp
  have hsmax : sqrt x ≤ 1000000000 := by
    apply (sqrt_le_iff).2
    constructor
    · norm_num
    · norm_num at hxhi ⊢; exact hxhi
  have hL0 : 0 ≤ log x := log_nonneg (by norm_num at hx; linarith)
  have hten : log (10 : ℝ) ≤ 9 := by
    have hh := log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have hLhi : log x ≤ 162 := by
    have hh := log_le_log hx0 hxhi
    rw [log_pow] at hh
    norm_num at hh
    linarith
  have hf0 : 0 < log x + (377 / 200 : ℝ) := by linarith
  have hfhi : log x + (377 / 200 : ℝ) ≤ 164 := by linarith
  have hxy : x < endpoint x := by
    unfold endpoint
    nlinarith [mul_pos hs0 hf0]
  have hy0 : 0 < endpoint x := hx0.trans hxy
  have hyhi : endpoint x ≤ (10 : ℝ)^19 := by
    have hm : sqrt x * (log x + (377 / 200 : ℝ)) ≤ 1000000000 * 164 :=
      mul_le_mul hsmax hfhi hf0.le (by norm_num)
    unfold endpoint
    norm_num at hxhi ⊢
    linarith
  have hsqrt : sqrt (endpoint x) ≤ sqrt x + (log x + 377 / 200) / 2 := by
    apply (sqrt_le_iff).2
    constructor
    · positivity
    · unfold endpoint
      nlinarith [sq_nonneg (log x + (377 / 200 : ℝ))]
  have hr : endpoint x / x - 1 = (log x + (377 / 200 : ℝ)) / sqrt x := by
    unfold endpoint
    field_simp [ne_of_gt hx0, ne_of_gt hs0]
    nlinarith [congrArg (fun v : ℝ => v * (log x + (377 / 200 : ℝ))) hs2]
  have hlog := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div (ne_of_gt hy0) (ne_of_gt hx0), hr] at hlog
  exact ⟨hx0, hs, hL0, hLhi, hxy, hyhi, hsqrt, by linarith⟩

theorem strict_sqrt_count (h : SafeTheta) {x : ℝ}
    (hx : (10 : ℝ)^10 ≤ x) (hxhi : x ≤ (10 : ℝ)^18) :
    sqrt x < ((RH080.Estimates.openPrimes x (endpoint x)).card : ℝ) := by
  rcases geometry hx hxhi with ⟨hx0, hs, hL0, hLhi, hxy, hyhi, hsqrt, hlog⟩
  have htx := h x hx (hxhi.trans (by norm_num))
  have hty := h (endpoint x) (hx.trans hxy.le) hyhi
  have count := RH080.Estimates.theta_sub_le_open_count hx0.le hxy.le
    (show 1 ≤ endpoint x by norm_num at hx; linarith)
  have hdiff : sqrt x * (log x + 377 / 200) -
      (1940785 / 1000000 : ℝ) * sqrt (endpoint x) +
      (60825 / 1000000 : ℝ) * sqrt x ≤
        Chebyshev.theta (endpoint x) - Chebyshev.theta x := by
    have he : endpoint x - x = sqrt x * (log x + 377 / 200) := by
      unfold endpoint
      ring
    linarith [htx.1, hty.2]
  have hm := scalar_margin hs hL0 hLhi
  have hmul := mul_le_mul_of_nonneg_left hsqrt
    (show (0 : ℝ) ≤ 1940785 / 1000000 by norm_num)
  have hexpand : (sqrt x + 1) * (log x + (log x + 377 / 200) / sqrt x) =
      sqrt x * log x + log x + (log x + 377 / 200) +
        (log x + 377 / 200) / sqrt x := by
    field_simp [ne_of_gt (sqrt_pos.2 hx0)]
    ring
  have hstrict : (sqrt x + 1) * (log x + (log x + 377 / 200) / sqrt x) <
      Chebyshev.theta (endpoint x) - Chebyshev.theta x := by
    rw [hexpand]
    nlinarith [hmul, hdiff]
  by_contra hn
  have hc : ((RH080.Estimates.openPrimes x (endpoint x)).card : ℝ) ≤ sqrt x :=
    le_of_not_gt hn
  have hly : 0 ≤ log (endpoint x) :=
    log_nonneg (by norm_num at hx; linarith)
  have ha : (((RH080.Estimates.openPrimes x (endpoint x)).card : ℝ) + 1) *
      log (endpoint x) ≤ (sqrt x + 1) * log (endpoint x) :=
    mul_le_mul_of_nonneg_right (by linarith) hly
  have hb := mul_le_mul_of_nonneg_left hlog (show 0 ≤ sqrt x + 1 by positivity)
  exact (not_le_of_gt hstrict) (count.trans (ha.trans hb))

end RHFrontier.FinitePopulationLocal

/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanAbelTransfer
namespace ButheRepair.FanPomerance.Abel
open Real Finset MeasureTheory
open ButheRepair.FanPomerance.Finite

/-- Exact existing literature input: BKLNW, arXiv2002.11068v2, PDF p16,
Corollary11.2, equation(3.39), table row k=2,M=3.965,X0=2.
Fan–Pomerance JNT254(2024), p183, last paragraph, cites this alternative.
This definition records the hypothesis; it does not assert or re-prove the paper. -/
def BKLNWCor11_2 : Prop := ∀ x : ℝ, 2 ≤ x →
  |Chebyshev.theta x - x| < (793 / 200) * x / Real.log x ^ 2

theorem epsilon_from_scaled_theta {q r : Nat} {δ : ℝ} (hq : q.Prime) (hqr : q ≤ r)
    (htheta : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ (1+δ)*t) :
    epsilonAt q r ≤ δ * ((Real.log (q : ℝ))⁻¹ - (Real.log (r : ℝ))⁻¹) +
      ((1+δ)*(q : ℝ)-IEANTN.primeThetaLeft q) * weight q := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hab : (q : ℝ) ≤ r := by exact_mod_cast hqr
  have hc := weightDeriv_continuousOn (b := (r : ℝ)) hq1
  have hIalpha : IntervalIntegrable (fun t => weightDeriv t * ((1+δ)*t)) volume (q : ℝ) r :=
    (hc.mul (continuousOn_const.mul continuousOn_id)).intervalIntegrable_of_Icc hab
  have hItheta : IntervalIntegrable (fun t => weightDeriv t * Chebyshev.theta t)
      volume (q : ℝ) r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    have hs := integrableOn_mul_sum_Icc primeLog (m := 0) (Nat.cast_nonneg q) hc.integrableOn_Icc
    simpa only [theta_as_primeLog] using hs
  have hint : (∫ t in (q : ℝ)..r, weightDeriv t * ((1+δ)*t)) ≤
      ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t := by
    apply intervalIntegral.integral_mono_on hab hIalpha hItheta
    intro t ht
    exact mul_le_mul_of_nonpos_left (htheta t ht) (weightDeriv_nonpos (hq1.trans_le ht.1))
  have hwr : 0 ≤ weight (r : ℝ) := by unfold weight; positivity
  have hend := mul_le_mul_of_nonneg_left (htheta (r : ℝ) ⟨hab,le_rfl⟩) hwr
  have heq : (∫ t in (q : ℝ)..r, weightDeriv t * ((1+δ)*t)) =
      (1+δ) * ((r : ℝ)*weight r+(Real.log (r : ℝ))⁻¹-
        ((q : ℝ)*weight q+(Real.log (q : ℝ))⁻¹)) := by
    rw [← integral_t_weightDeriv hq1 hab, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  unfold epsilonAt
  rw [inclusive_weighted_sum hq hqr]
  calc
    -1 / Real.log (q : ℝ) + 1 / Real.log (r : ℝ) +
        (weight r * Chebyshev.theta r - weight q * IEANTN.primeThetaLeft q -
          ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t)
      ≤ -1 / Real.log (q : ℝ) + 1 / Real.log (r : ℝ) +
        (weight r * ((1+δ)*r) - weight q * IEANTN.primeThetaLeft q -
          ∫ t in (q : ℝ)..r, weightDeriv t * ((1+δ)*t)) := by linarith
    _ = δ * ((Real.log (q : ℝ))⁻¹ - (Real.log (r : ℝ))⁻¹) +
        ((1+δ)*(q : ℝ)-IEANTN.primeThetaLeft q)*weight q := by rw [heq]; ring

theorem factor_from_scaled_theta {q r : Nat} {δ : ℝ} (hq : q.Prime) (hqr : q ≤ r)
    (hδ : 0 ≤ δ)
    (htheta : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ (1+δ)*t)
    (hleft : (q : ℝ)-IEANTN.primeThetaLeft q ≤ δ*q+Real.log q) :
    epsilonAt q r * Real.log q ≤ δ + 2*δ / Real.log q + 1/(q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (hq.one_lt.trans_le hqr)
  have hlr : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have he := mul_le_mul_of_nonneg_right (epsilon_from_scaled_theta hq hqr htheta) hlq.le
  have hA : ((1+δ)*(q : ℝ)-IEANTN.primeThetaLeft q) ≤ 2*δ*q+Real.log q := by linarith
  have hw : 0 ≤ weight (q : ℝ)*Real.log q := by unfold weight; positivity
  have hAe := mul_le_mul_of_nonneg_right hA hw
  have hcancel : (2*δ*(q : ℝ)+Real.log q) * (weight q*Real.log q) =
      2*δ/Real.log q+1/(q : ℝ) := by
    unfold weight
    field_simp
    <;> ring
  rw [hcancel] at hAe
  have hD : δ*((Real.log (q : ℝ))⁻¹-(Real.log (r : ℝ))⁻¹)*Real.log q ≤ δ := by
    have heq : δ*((Real.log (q : ℝ))⁻¹-(Real.log (r : ℝ))⁻¹)*Real.log q =
        δ - δ*Real.log q/Real.log r := by field_simp <;> ring
    rw [heq]
    have hn : 0 ≤ δ*Real.log q/Real.log r := by positivity
    linarith
  nlinarith

theorem log_large_prime {q : Nat} (hq : 100000000000000 ≤ q) :
    (32 : ℝ) < Real.log q := by
  have hten : (23/10 : ℝ) < Real.log 10 := by
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_gt_d9
    have ht := Real.log_ten_eq
    linarith
  have heq : Real.log (100000000000000 : ℝ) = 14 * Real.log 10 := by
    rw [show (100000000000000 : ℝ) = 10^(14 : Nat) by norm_num, Real.log_pow]
    norm_num
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ)<100000000000000)
    (by exact_mod_cast hq : (100000000000000 : ℝ) ≤ q)
  linarith

/-- Original final large-endpoint branch, with the published numerical source explicit. -/
theorem large_equation23 (source : BKLNWCor11_2) {q r : Nat}
    (hq : q.Prime) (hr : r.Prime) (hlarge : 100000000000000 ≤ q) (hqr : q ≤ r) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  have hlog := log_large_prime hlarge
  have hqR : (100000000000000 : ℝ) ≤ q := by exact_mod_cast hlarge
  have hlq : 0 < Real.log (q : ℝ) := by linarith
  have uniform : ∀ t : ℝ, (q : ℝ) ≤ t →
      |Chebyshev.theta t-t| ≤ (1/250 : ℝ)*t := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hlt : (32 : ℝ) < Real.log t := hlog.trans_le
      (Real.log_le_log (by linarith : (0 : ℝ)<q) ht)
    have hsquare : (1024 : ℝ) < Real.log t ^ 2 := by nlinarith
    have hcoeff : (793/200 : ℝ)/Real.log t^2 ≤ 1/250 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ)<Real.log t^2)).mpr
      nlinarith
    calc
      |Chebyshev.theta t-t| ≤ (793/200)*t/Real.log t^2 := (source t ht2).le
      _ = t*((793/200)/Real.log t^2) := by ring
      _ ≤ (1/250 : ℝ)*t := by nlinarith [mul_le_mul_of_nonneg_left hcoeff ht0]
  have hup : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ (1+(1/250 : ℝ))*t := by
    intro t ht
    have hh := (abs_le.mp (uniform t ht.1)).2
    linarith
  have hleft : (q : ℝ)-IEANTN.primeThetaLeft q ≤ (1/250 : ℝ)*q+Real.log q := by
    have hh := (abs_le.mp (uniform q le_rfl)).1
    have hj : IEANTN.primeThetaLeft q = Chebyshev.theta (q : ℝ)-Real.log q :=
      ButheRepair.Analytic.prime_theta_left_eq_sub hq
    rw [hj]
    linarith
  have hf := factor_from_scaled_theta hq hqr (by norm_num : (0 : ℝ)≤1/250) hup hleft
  have hb : 2*(1/250 : ℝ)/Real.log q ≤ 1/4000 := by
    apply (div_le_iff₀ hlq).mpr
    linarith
  have hi : 1/(q : ℝ) ≤ 1/1000 := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ)<q)).mpr
    linarith
  apply equation_23_from_factor (epsilon_factor_nonneg hq hr)
  unfold factorCap
  linarith

theorem large_endpoint_forces_q {q r : Nat}
    (hr : 10000000000000000000 < r) (hpow : r^3 ≤ q^4) :
    100000000000000 < q := by
  by_contra hn
  have hu := Nat.pow_le_pow_left (by omega : q ≤ 100000000000000) 4
  have hl := Nat.pow_le_pow_left hr.le 3
  norm_num at hu hl
  omega

theorem large_endpoint_equation23 (source : BKLNWCor11_2) {q r : Nat}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r)
    (hendpoint : 10000000000000000000 < r)
    (hrange : (r : ℝ) ≤ (q : ℝ) ^ (4 / 3 : ℝ)) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  exact large_equation23 source hq hr
    (large_endpoint_forces_q hendpoint (admissible_real_endpoint_iff.mp hrange)).le hqr

end ButheRepair.FanPomerance.Abel

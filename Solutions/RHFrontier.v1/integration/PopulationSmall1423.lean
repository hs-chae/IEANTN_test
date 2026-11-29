/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationDensity1423

noncomputable section
open Real Set
namespace RHFrontier.PNT

theorem population_small1423_algebra {c L s : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 3)
    (hL : 7 ≤ L) (hs : 37 ≤ s) (hr : L / s ≤ 9 / 40) :
    (((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / L) * s + 1) *
        (L + c * L / s) <
      c * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * c * L := by
  have hs0 : 0 < s := by linarith only [hs]
  have hL0 : 0 < L := by linarith only [hL]
  have hc0 : 0 ≤ c := by linarith only [hc.1]
  have tail : (21 / 5 : ℝ) / L ≤ 3 / 5 := by
    apply (div_le_iff₀ hL0).mpr
    linarith only [hL]
  have cr : c * (L / s) ≤ c * (9 / 40) := mul_le_mul_of_nonneg_left hr hc0
  have vpos : 0 ≤ (8 / 9 : ℝ) * c - 18203 / 20000 + 39 / 40 + (21 / 5 : ℝ) / L := by
    have ht0 : 0 ≤ (21 / 5 : ℝ) / L := by positivity
    linarith only [hc.1, ht0]
  have vupper : (8 / 9 : ℝ) * c - 18203 / 20000 + 39 / 40 + (21 / 5 : ℝ) / L ≤
      (8 / 9 : ℝ) * c + 13297 / 20000 := by linarith only [tail]
  have part := mul_le_mul cr vupper vpos (mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 9 / 40))
  have small : c * (L / s) / s ≤ c * (9 / 40) / 37 := by
    apply (div_le_iff₀ hs0).mpr
    nlinarith only [cr, hs, hc0]
  have lead := mul_le_mul_of_nonneg_left hL (show 0 ≤ c / 9 + 18203 / 20000 by positivity)
  have quadratic := mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)
  have margin : 0 < (c / 9 + 18203 / 20000) * L - 61 / 10 -
      c * (L / s) * ((8 / 9 : ℝ) * c - 18203 / 20000 + 39 / 40 + (21 / 5 : ℝ) / L) -
      L / s - c * (L / s) / s := by
    nlinarith only [lead, quadratic, part, hr, small, hc.1, hc.2]
  have identity : s * ((c / 9 + 18203 / 20000) * L - 61 / 10 -
      c * (L / s) * ((8 / 9 : ℝ) * c - 18203 / 20000 + 39 / 40 + (21 / 5 : ℝ) / L) -
      L / s - c * (L / s) / s) =
      c * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * c * L -
      (((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / L) * s + 1) *
        (L + c * L / s) := by
    field_simp
    <;> ring
  have positive := mul_pos hs0 margin
  linarith only [positive, identity]

theorem population_small1423_finite
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    {c : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 3) {x : ℝ} (hx : 1423 ≤ x) (hx10 : x ≤ exp 10) :
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + c * sqrt x * log x)).card : ℝ) := by
  obtain ⟨hx0, hL7, hs37, hr⟩ := population_1423_geometry hx
  have hc0 : 0 ≤ c := by linarith only [hc.1]
  have hL0 : 0 ≤ log x := by linarith only [hL7]
  have hs0 : 0 < sqrt x := sqrt_pos.mpr hx0
  have hsquare := sq_sqrt hx0.le
  have hself : sqrt x ≤ x := by nlinarith only [hs37, hsquare]
  have hL10 : log x ≤ 10 := by simpa using log_le_log hx0 hx10
  have hab : x ≤ x + c * sqrt x * log x := by
    linarith [mul_nonneg (mul_nonneg hc0 (sqrt_nonneg x)) hL0]
  have hy0 : 0 < x + c * sqrt x * log x := hx0.trans_le hab
  have hy1423 : 1423 ≤ x + c * sqrt x * log x := hx.trans hab
  have hy1 : 1 ≤ x + c * sqrt x * log x := by linarith only [hy1423]
  have hwidth : c * sqrt x * log x ≤ 30 * x := by
    have hcL : c * log x ≤ 30 := by
      have h := mul_le_mul hc.2 hL10 hL0 (by norm_num : (0 : ℝ) ≤ 3)
      norm_num at h
      exact h
    calc
      c * sqrt x * log x = (c * log x) * sqrt x := by ring
      _ ≤ 30 * sqrt x := mul_le_mul_of_nonneg_right hcL (sqrt_nonneg x)
      _ ≤ 30 * x := by linarith only [hself]
  have he10 : exp 10 ≤ (3 : ℝ) ^ 10 := by
    have hp := pow_le_pow_left₀ (exp_nonneg 1)
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 10
    rw [← exp_nat_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hyupper : x + c * sqrt x * log x ≤ (10 : ℝ) ^ 19 := by
    nlinarith only [hwidth, hx10.trans he10]
  have hsqrt : sqrt (x + c * sqrt x * log x) ≤ sqrt x + c * log x / 2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hsquare, sq_nonneg (c * log x)]
  have hlog : log (x + c * sqrt x * log x) ≤ log x + c * log x / sqrt x := by
    have hratio : (x + c * sqrt x * log x) / x = 1 + c * log x / sqrt x := by
      rw [add_div, div_self hx0.ne']
      congr 1
      apply (div_eq_div_iff hx0.ne' hs0.ne').mpr
      calc
        c * sqrt x * log x * sqrt x = c * log x * (sqrt x) ^ 2 := by ring
        _ = c * log x * x := by rw [hsquare]
    have tangent := log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [log_div hy0.ne' hx0.ne', hratio] at tangent
    linarith only [tangent]
  have sourceX := hThetaLower x (by linarith : 1 ≤ x) (hab.trans hyupper)
  have sourceY := hTheta (x + c * sqrt x * log x) hy1423 hyupper
  have thetaLower : c * sqrt x * log x - (19 / 10 : ℝ) * sqrt x -
      (39 / 40 : ℝ) * c * log x <
      Chebyshev.theta (x + c * sqrt x * log x) - Chebyshev.theta x := by
    nlinarith only [sourceX, sourceY, hsqrt]
  have count := RH080.Estimates.theta_sub_le_open_count hx0.le hab hy1
  change Chebyshev.theta (x + c * sqrt x * log x) - Chebyshev.theta x ≤
    (((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) + 1) *
      log (x + c * sqrt x * log x) at count
  have hcoef0 : 0 ≤ (8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x := by
    have ht0 : 0 ≤ (21 / 5 : ℝ) / log x := div_nonneg (by norm_num) hL0
    linarith only [hc.1, ht0]
  have target0 : 0 ≤ ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x + 1 := by positivity
  have weight := mul_le_mul_of_nonneg_left hlog target0
  have algebra := population_small1423_algebra hc hL7 hs37 hr
  by_contra denied
  have cardBound := le_of_not_gt denied
  have scaled := mul_le_mul_of_nonneg_right (add_le_add_right cardBound 1) (log_nonneg hy1)
  linarith only [thetaLower, count, scaled, weight, algebra]


theorem population_small1423_full
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family)
    {c : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 3) {x : ℝ} (hx : 1423 ≤ x) :
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) := by
  by_cases late : exp 10 ≤ x
  · exact population_exp10_full hTheta hThetaLower tail c ⟨hc.1, hc.2.trans (by norm_num)⟩ x late
  · exact population_small1423_finite hTheta hThetaLower hc hx (le_of_not_ge late)

/-- Retain every target m≤√x in a window shorter by 4.725√x, already at1423. -/
theorem shifted_sqrt_population1423
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ} (hx : 1423 ≤ x) :
    sqrt x < ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x)).card : ℝ) := by
  obtain ⟨hx0, hL7, hs37, hr⟩ := population_1423_geometry hx
  have hL0 : 0 < log x := by linarith only [hL7]
  let c : ℝ := 343827 / 160000 - (189 / 40 : ℝ) / log x
  have hterm : (189 / 40 : ℝ) / log x ≤ 27 / 40 := by
    apply (div_le_iff₀ hL0).2
    linarith only [hL7]
  have ht0 : 0 ≤ (189 / 40 : ℝ) / log x := by positivity
  have hc : c ∈ Icc (103 / 100 : ℝ) 3 := by
    dsimp [c]
    constructor <;> linarith only [hterm, ht0]
  have h := population_small1423_full hTheta hThetaLower tail hc hx
  have hcoef : (8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x = 1 := by
    dsimp [c]
    ring
  have hwidth : x + c * sqrt x * log x =
      x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x := by
    dsimp [c]
    field_simp [hL0.ne']
    <;> ring
  simpa only [hcoef, one_mul, hwidth] using h

end RHFrontier.PNT

#print axioms RHFrontier.PNT.population_small1423_algebra
#print axioms RHFrontier.PNT.population_small1423_finite
#print axioms RHFrontier.PNT.population_small1423_full
#print axioms RHFrontier.PNT.shifted_sqrt_population1423

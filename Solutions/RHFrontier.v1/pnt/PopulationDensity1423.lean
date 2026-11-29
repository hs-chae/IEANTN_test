/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationEarlier

/-! The fixed density-one width has enough finite theta slack to reach Büthe's
exact lower source endpoint, unlike the full C≤16 family. -/
namespace RHFrontier.PNT
open Real

theorem population_1423_geometry {x : ℝ} (hx : 1423 ≤ x) :
    0 < x ∧ 7 ≤ log x ∧ 37 ≤ sqrt x ∧ log x / sqrt x ≤ 9 / 40 := by
  have hx0 : 0 < x := by linarith only [hx]
  have he7 : exp 7 < (1423 : ℝ) := by
    have hbase : exp 1 ≤ (11 / 4 : ℝ) := exp_one_lt_d9.le.trans (by norm_num)
    have hp := pow_le_pow_left₀ (exp_nonneg 1) hbase 7
    rw [← exp_nat_mul] at hp
    norm_num at hp
    linarith only [hp]
  have hL7 : 7 ≤ log x := by
    simpa using log_le_log (exp_pos 7) (he7.le.trans hx)
  have hs0 : 0 < sqrt x := sqrt_pos.mpr hx0
  have hsquare := sq_sqrt hx0.le
  have hs37 : (37 : ℝ) ≤ sqrt x := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg x)).mp
    rw [hsquare]
    linarith only [hx]
  have log37 : log (37 : ℝ) ≤ 4 := by
    have taylor := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 9
    norm_num [Finset.sum_range_succ] at taylor
    have leexp : (37 : ℝ) ≤ exp 4 := by linarith only [taylor]
    simpa using log_le_log (by norm_num : (0 : ℝ) < 37) leexp
  have hlog : log x = 2 * log (sqrt x) := by
    calc
      log x = log ((sqrt x) ^ 2) := congrArg log hsquare.symm
      _ = _ := by rw [log_pow]; norm_num
  have tangent := log_le_sub_one_of_pos (div_pos hs0 (by norm_num : (0 : ℝ) < 37))
  rw [log_div hs0.ne' (by norm_num : (37 : ℝ) ≠ 0)] at tangent
  refine ⟨hx0, hL7, hs37, ?_⟩
  apply (div_le_iff₀ hs0).mpr
  linarith only [hlog, tangent, log37, hs37]

#print axioms population_1423_geometry

theorem population_density1423_algebra {L s : ℝ} (hL : 7 ≤ L)
    (hs : 37 ≤ s) (hr : L / s ≤ 9 / 40) :
    ((1 + (21 / 5 : ℝ) / L) * s + 1) *
        (L + (343827 / 160000 : ℝ) * L / s) <
      (343827 / 160000 : ℝ) * s * L - (19 / 10 : ℝ) * s -
        (39 / 40 : ℝ) * (343827 / 160000 : ℝ) * L := by
  let c : ℝ := 343827 / 160000
  have hs0 : 0 < s := by linarith only [hs]
  have hL0 : 0 < L := by linarith only [hL]
  have tail : (21 / 5 : ℝ) / L ≤ 3 / 5 := by
    apply (div_le_iff₀ hL0).mpr
    linarith only [hL]
  have cr : c * (L / s) ≤ c * (9 / 40) := by dsimp [c]; linarith only [hr]
  have vpos : 0 ≤ 1 + 39 / 40 + (21 / 5 : ℝ) / L := by positivity
  have vupper : 1 + 39 / 40 + (21 / 5 : ℝ) / L ≤ 103 / 40 := by linarith only [tail]
  have part := mul_le_mul cr vupper vpos (show 0 ≤ c * (9 / 40) by dsimp [c]; norm_num)
  have small : c * (L / s) / s ≤ c * (9 / 40) / 37 := by
    apply (div_le_iff₀ hs0).mpr
    dsimp [c] at *
    linarith only [cr, hs]
  have margin : 0 < (c - 1) * L - 61 / 10 -
      c * (L / s) * (1 + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - c * (L / s) / s := by
    dsimp [c] at *
    linarith only [hL, part, hr, small]
  have identity : s * ((c - 1) * L - 61 / 10 -
      c * (L / s) * (1 + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - c * (L / s) / s) =
      c * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * c * L -
      ((1 + (21 / 5 : ℝ) / L) * s + 1) * (L + c * L / s) := by
    field_simp
    <;> ring
  have positive := mul_pos hs0 margin
  dsimp [c] at identity positive
  linarith only [positive, identity]

#print axioms population_density1423_algebra

theorem population_density1423_finite
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    {x : ℝ} (hx : 1423 ≤ x) (hx10 : x ≤ exp 10) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) := by
  let c : ℝ := 343827 / 160000
  obtain ⟨hx0, hL7, hs37, hr⟩ := population_1423_geometry hx
  have hc0 : 0 ≤ c := by dsimp [c]; norm_num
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
  have hwidth : c * sqrt x * log x ≤ 22 * x := by
    have scale := mul_le_mul_of_nonneg_left hL10 (show 0 ≤ c * sqrt x by positivity)
    dsimp [c] at scale ⊢
    linarith only [scale, hself, hx0]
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
    dsimp [c]
    nlinarith only [hsquare, sq_nonneg (log x)]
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
  have target0 : 0 ≤ (1 + (21 / 5 : ℝ) / log x) * sqrt x + 1 := by positivity
  have weight := mul_le_mul_of_nonneg_left hlog target0
  have algebra := population_density1423_algebra hL7 hs37 hr
  by_contra denied
  have cardBound := le_of_not_gt denied
  have scaled := mul_le_mul_of_nonneg_right (add_le_add_right cardBound 1) (log_nonneg hy1)
  dsimp [c] at thetaLower count scaled weight
  linarith only [thetaLower, count, scaled, weight, algebra]

#print axioms population_density1423_finite

/-- The existing density-one statement, including its positive logarithmic term,
now starts at the exact lower endpoint of Büthe's directional theta bound. -/
theorem population_density_one_1423
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ} (hx : 1423 ≤ x) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) := by
  by_cases late : exp 10 ≤ x
  · exact population_density_one_exp10 hTheta hThetaLower tail late
  · exact population_density1423_finite hTheta hThetaLower hx (le_of_not_ge late)

#print axioms population_density_one_1423

end RHFrontier.PNT

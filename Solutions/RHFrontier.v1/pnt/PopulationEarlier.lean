/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaTransport
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.PrimeInterval.v4.Conclusions
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite-range bridge from Büthe's two directional theta estimates to the
existing full prime-population frontier. Büthe's published computation remains
an explicit named source premise. The old ordinary-RH tail is unchanged. -/

namespace RHFrontier.PNT

open Real

 theorem population_exp10_algebra {C L s : ℝ}
    (hC : (103 / 100 : ℝ) ≤ C) (hC16 : C ≤ 16) (hL : 10 ≤ L)
    (hs : 140 ≤ s) (hr : L / s ≤ 1 / 14) :
    (((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / L) * s + 1) *
        (L + C * L / s) < C * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * C * L := by
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have hC0 : 0 ≤ C := by linarith
  let k : ℝ := (8 / 9) * C - 18203 / 20000
  have hk : 0 < k := by dsimp [k]; linarith
  have htail : (21 / 5 : ℝ) / L ≤ 21 / 50 := by
    apply (div_le_iff₀ hL0).mpr
    linarith
  have hv : 0 ≤ k + 39 / 40 + (21 / 5 : ℝ) / L := by positivity
  have hvupper : k + 39 / 40 + (21 / 5 : ℝ) / L ≤ (8 / 9 : ℝ) * C + 7 / 5 := by
    dsimp [k]
    linarith only [htail]
  have hcr : C * (L / s) ≤ C / 14 := by nlinarith only [hr, hC0]
  have hpart := mul_le_mul hcr hvupper hv (show 0 ≤ C / 14 by positivity)
  have hsmall : C * (L / s) / s ≤ 2 / 245 := by
    apply (div_le_iff₀ hs0).mpr
    have hcr8 : C * (L / s) ≤ 8 / 7 := by linarith only [hcr, hC16]
    linarith only [hcr8, hs]
  have hmain := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ C - k by dsimp [k]; linarith)
  have hCsq : C ^ 2 ≤ 16 * C := by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC16)]
  have margin : 0 < (C - k) * L - 61 / 10 -
      C * (L / s) * (k + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - C * (L / s) / s := by
    dsimp [k] at *
    nlinarith only [hmain, hpart, hr, hsmall, hCsq, hC, hC16]
  have identity : s * ((C - k) * L - 61 / 10 -
      C * (L / s) * (k + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - C * (L / s) / s) =
      C * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * C * L -
      ((k + (21 / 5 : ℝ) / L) * s + 1) * (L + C * L / s) := by
    field_simp
    <;> ring
  have positive := mul_pos hs0 margin
  dsimp [k] at identity positive
  linarith only [positive, identity]

#print axioms population_exp10_algebra

theorem population_exp10_geometry {x : ℝ} (hx : exp 10 ≤ x) :
    0 < x ∧ 10 ≤ log x ∧ 140 ≤ sqrt x ∧ log x / sqrt x ≤ 1 / 14 := by
  have hx0 : 0 < x := (exp_pos 10).trans_le hx
  have hL : 10 ≤ log x := by simpa using log_le_log (exp_pos 10) hx
  have e5 : (140 : ℝ) < exp 5 := by
    have taylor := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 12
    norm_num [Finset.sum_range_succ] at taylor
    linarith only [taylor]
  let u : ℝ := log x / 2 - 5
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hL]
  have hexp : sqrt x = exp 5 * exp u := by
    rw [← exp_add, sqrt_eq_rpow, rpow_def_of_pos hx0]
    congr 1
    dsimp [u]
    ring
  have prod := mul_lt_mul_of_pos_right e5 (exp_pos u)
  have linear := mul_le_mul_of_nonneg_left (add_one_le_exp u) (by norm_num : (0 : ℝ) ≤ 140)
  have lower : 14 * log x < sqrt x := by
    rw [hexp]
    dsimp [u] at linear
    nlinarith only [prod, linear, hL]
  refine ⟨hx0, hL, by linarith only [lower, hL], ?_⟩
  apply (div_le_iff₀ (sqrt_pos.mpr hx0)).mpr
  linarith only [lower]

#print axioms population_exp10_geometry

theorem population_window_geometry {C x : ℝ}
    (hC : (103 / 100 : ℝ) ≤ C) (hC16 : C ≤ 16)
    (hx : exp 10 ≤ x) (hx24 : x ≤ exp 24) :
    let y := x + C * sqrt x * log x
    1423 ≤ y ∧ y ≤ (10 : ℝ) ^ 19 ∧ x ≤ y ∧
      sqrt y ≤ sqrt x + C * log x / 2 ∧ log y ≤ log x + C * log x / sqrt x := by
  dsimp only
  obtain ⟨hx0, hL10, hs140, hr⟩ := population_exp10_geometry hx
  have hC0 : 0 ≤ C := by linarith
  have hL0 : 0 ≤ log x := by linarith
  have hs0 : 0 < sqrt x := sqrt_pos.mpr hx0
  have hsquare := sq_sqrt hx0.le
  have hx19600 : (19600 : ℝ) ≤ x := by nlinarith only [hs140, hsquare]
  have hL24 : log x ≤ 24 := by simpa using log_le_log hx0 hx24
  have hab : x ≤ x + C * sqrt x * log x := by
    linarith [mul_nonneg (mul_nonneg hC0 (sqrt_nonneg x)) hL0]
  have hy0 : 0 < x + C * sqrt x * log x := hx0.trans_le hab
  have hself : sqrt x ≤ x := by nlinarith only [hs140, hsquare]
  have hwidth : C * sqrt x * log x ≤ 384 * x := by
    calc
      _ ≤ 16 * sqrt x * log x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC16 (sqrt_nonneg x)) hL0
      _ ≤ 16 * sqrt x * 24 := mul_le_mul_of_nonneg_left hL24 (by positivity)
      _ ≤ 384 * x := by linarith only [hself]
  have he24 : exp 24 ≤ (3 : ℝ) ^ 24 := by
    have hp := pow_le_pow_left₀ (exp_nonneg 1)
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 24
    rw [← exp_nat_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hyupper : x + C * sqrt x * log x ≤ (10 : ℝ) ^ 19 := by
    nlinarith only [hwidth, hx24.trans he24]
  refine ⟨by linarith only [hx19600, hab], hyupper, hab, ?_, ?_⟩
  · apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hsquare, sq_nonneg (C * log x)]
  · have hratio : (x + C * sqrt x * log x) / x = 1 + C * log x / sqrt x := by
      rw [add_div, div_self hx0.ne']
      congr 1
      apply (div_eq_div_iff hx0.ne' hs0.ne').mpr
      calc
        C * sqrt x * log x * sqrt x = C * log x * (sqrt x) ^ 2 := by ring
        _ = C * log x * x := by rw [hsquare]
    have tangent := log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [log_div hy0.ne' hx0.ne', hratio] at tangent
    linarith only [tangent]

#print axioms population_window_geometry

theorem population_exp10_finite
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    {C x : ℝ} (hC : (103 / 100 : ℝ) ≤ C) (hC16 : C ≤ 16)
    (hx : exp 10 ≤ x) (hx24 : x ≤ exp 24) :
    ((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + C * sqrt x * log x)).card : ℝ) := by
  obtain ⟨hx0, hL10, hs140, hr⟩ := population_exp10_geometry hx
  obtain ⟨hy1423, hyupper, hxy, hsqrt, hlog⟩ := population_window_geometry hC hC16 hx hx24
  have hx1 : 1 ≤ x := by nlinarith only [hs140, sq_sqrt hx0.le]
  have hy1 : 1 ≤ x + C * sqrt x * log x := hx1.trans hxy
  have sourceX := hThetaLower x hx1 (hxy.trans hyupper)
  have sourceY := hTheta (x + C * sqrt x * log x) hy1423 hyupper
  have thetaLower : C * sqrt x * log x - (19 / 10 : ℝ) * sqrt x -
      (39 / 40 : ℝ) * C * log x <
      Chebyshev.theta (x + C * sqrt x * log x) - Chebyshev.theta x := by
    nlinarith only [sourceX, sourceY, hsqrt]
  have count := RH080.Estimates.theta_sub_le_open_count hx0.le hxy hy1
  change Chebyshev.theta (x + C * sqrt x * log x) - Chebyshev.theta x ≤
    (((IEANTN.PrimeWindows.primesBetween x (x + C * sqrt x * log x)).card : ℝ) + 1) *
      log (x + C * sqrt x * log x) at count
  have target0 : 0 ≤ ((8 / 9 : ℝ) * C - 18203 / 20000 +
      (21 / 5 : ℝ) / log x) * sqrt x + 1 := by
    have leading : 0 ≤ (8 / 9 : ℝ) * C - 18203 / 20000 := by linarith only [hC]
    have lognonneg : 0 ≤ log x := by linarith only [hL10]
    positivity
  have weight := mul_le_mul_of_nonneg_left hlog target0
  have algebra := population_exp10_algebra hC hC16 hL10 hs140 hr
  by_contra denied
  have cardBound := le_of_not_gt denied
  have scaled := mul_le_mul_of_nonneg_right (add_le_add_right cardBound 1) (log_nonneg hy1)
  linarith only [thetaLower, count, scaled, weight, algebra]

#print axioms population_exp10_finite

/-- The original full real-C strict frontier, with onset lowered from exp24 to exp10.
Both Büthe source contracts and the unchanged old tail are explicit premises. -/
theorem population_exp10_full
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    ∀ C ∈ Set.Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, exp 10 ≤ x →
      ((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
        ((IEANTN.PrimeWindows.primesBetween x (x + C * sqrt x * log x)).card : ℝ) := by
  intro C hC x hx
  by_cases late : exp 24 ≤ x
  · exact tail C hC x late
  · exact population_exp10_finite hTheta hThetaLower hC.1 hC.2 hx (le_of_not_ge late)

#print axioms population_exp10_full

theorem population_density_one_exp10
    (hTheta : Buthe.v1.theorem_2_theta) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ} (hx : exp 10 ≤ x) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) := by
  have h := population_exp10_full hTheta hThetaLower tail (343827 / 160000)
    (by norm_num : (343827 / 160000 : ℝ) ∈ Set.Icc (103 / 100 : ℝ) 16) x hx
  norm_num at h
  exact h

#print axioms population_density_one_exp10

end RHFrontier.PNT

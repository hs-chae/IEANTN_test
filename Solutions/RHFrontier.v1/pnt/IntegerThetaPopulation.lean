/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationEarlier

/-! The printed real-theta source has a noninteger counterexample. These
stronger conditional consumers instead require only its integer restriction,
then explicitly carry the one-unit floor interpolation allowance. The integer
restriction remains a named literature input, not an assertion proved here. -/
namespace RHFrontier.PNT
open Real

/-- The recoverable natural-integer restriction of the published claim. -/
def IntegerThetaUpper : Prop :=
  ∀ n : ℕ, 1423 ≤ n → (n : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) →
    (n : ℝ) - Chebyshev.theta n ≤ (195 / 100 : ℝ) * sqrt n

/-- The exact real consequence, including the floor interpolation allowance. -/
def RealThetaUpperSlack : Prop :=
  ∀ y : ℝ, 1423 ≤ y → y ≤ (10 : ℝ) ^ (19 : ℕ) →
    y - Chebyshev.theta y ≤ (195 / 100 : ℝ) * sqrt y + 1

 theorem integer_theta_upper_slack (h : IntegerThetaUpper) : RealThetaUpperSlack := by
  intro y hy hymax
  have hy0 : 0 ≤ y := by linarith
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hn : 1423 ≤ ⌊y⌋₊ := Nat.le_floor hy
  have source := h ⌊y⌋₊ hn (hfloor.trans hymax)
  have root := Real.sqrt_le_sqrt hfloor
  have theta := Chebyshev.theta_eq_theta_coe_floor y
  linarith only [source, root, theta, hlt]

 theorem population_exp10_integer_algebra {C L s : ℝ}
    (hC : (103 / 100 : ℝ) ≤ C) (hC16 : C ≤ 16) (hL : 10 ≤ L)
    (hs : 140 ≤ s) (hr : L / s ≤ 1 / 14) :
    (((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / L) * s + 1) *
        (L + C * L / s) < C * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * C * L - 1 := by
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
  have margin : (1 / 140 : ℝ) < (C - k) * L - 61 / 10 -
      C * (L / s) * (k + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - C * (L / s) / s := by
    dsimp [k] at *
    nlinarith only [hmain, hpart, hr, hsmall, hCsq, hC, hC16]
  have identity : s * ((C - k) * L - 61 / 10 -
      C * (L / s) * (k + 39 / 40 + (21 / 5 : ℝ) / L) - L / s - C * (L / s) / s) =
      C * s * L - (19 / 10 : ℝ) * s - (39 / 40 : ℝ) * C * L -
      ((k + (21 / 5 : ℝ) / L) * s + 1) * (L + C * L / s) := by
    field_simp
    ring
  have positive := mul_lt_mul_of_pos_left margin hs0
  dsimp [k] at identity positive
  linarith only [positive, identity, hs]

theorem population_exp10_finite_integer
    (hTheta : IntegerThetaUpper) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    {C x : ℝ} (hC : (103 / 100 : ℝ) ≤ C) (hC16 : C ≤ 16)
    (hx : exp 10 ≤ x) (hx24 : x ≤ exp 24) :
    ((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + C * sqrt x * log x)).card : ℝ) := by
  obtain ⟨hx0, hL10, hs140, hr⟩ := population_exp10_geometry hx
  obtain ⟨hy1423, hyupper, hxy, hsqrt, hlog⟩ := population_window_geometry hC hC16 hx hx24
  have hx1 : 1 ≤ x := by nlinarith only [hs140, sq_sqrt hx0.le]
  have hy1 : 1 ≤ x + C * sqrt x * log x := hx1.trans hxy
  have sourceX := hThetaLower x hx1 (hxy.trans hyupper)
  have sourceY := integer_theta_upper_slack hTheta (x + C * sqrt x * log x) hy1423 hyupper
  have thetaLower : C * sqrt x * log x - (19 / 10 : ℝ) * sqrt x -
      (39 / 40 : ℝ) * C * log x - 1 <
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
  have algebra := population_exp10_integer_algebra hC hC16 hL10 hs140 hr
  by_contra denied
  have cardBound := le_of_not_gt denied
  have scaled := mul_le_mul_of_nonneg_right (add_le_add_right cardBound 1) (log_nonneg hy1)
  linarith only [thetaLower, count, scaled, weight, algebra]


/-- Same complete C-family, same count and onset, with the weaker integer input. -/
theorem population_exp10_full_integer
    (hTheta : IntegerThetaUpper) (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    ∀ C ∈ Set.Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, exp 10 ≤ x →
      ((8 / 9 : ℝ) * C - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
        ((IEANTN.PrimeWindows.primesBetween x (x + C * sqrt x * log x)).card : ℝ) := by
  intro C hC x hx
  by_cases late : exp 24 ≤ x
  · exact tail C hC x late
  · exact population_exp10_finite_integer hTheta hThetaLower hC.1 hC.2 hx (le_of_not_ge late)

#print axioms integer_theta_upper_slack
#print axioms population_exp10_integer_algebra
#print axioms population_exp10_finite_integer
#print axioms population_exp10_full_integer
end RHFrontier.PNT

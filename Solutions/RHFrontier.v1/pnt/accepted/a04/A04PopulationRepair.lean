/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import A04SignedTheta
import PopulationEarlier

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.A04.PopulationRepair

theorem actual_theta_caps
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : (10 : ℝ) ^ 10 ≤ x) (hx' : x ≤ (10 : ℝ) ^ 19) :
    (60825 / 1000000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
      x - Chebyshev.theta x ≤ (1940785 / 1000000 : ℝ) * sqrt x := by
  have hData : SignedTheta.table1 = Buthe.v1.table_1 := by
    norm_num [SignedTheta.table1, Buthe.v1.table_1]
  have hT : SignedTheta.Table1 := by
    simpa only [SignedTheta.Table1, Buthe.v1.table_1_interval_bounds, hData] using hTable
  have cap := SignedTheta.cap_global hPsi hT hx hx'
  norm_num at cap ⊢
  exact cap

theorem exp10_le_onset : exp 10 ≤ (10 : ℝ) ^ 10 := by
  have hp := pow_le_pow_left₀ (exp_nonneg 1)
    (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 10
  rw [← exp_nat_mul] at hp
  norm_num at hp ⊢
  exact hp.trans (by norm_num)

/-- Source-valid local bridge. Only the independently matched psi source and
all31 Table1 rows are used at the finite endpoints. -/
theorem finite_family
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    {c x : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 16)
    (hx : (10 : ℝ) ^ 10 ≤ x) (hx24 : x ≤ exp 24) :
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) := by
  have hx10 := exp10_le_onset.trans hx
  obtain ⟨hx0, hL10, hs140, hr⟩ := RHFrontier.PNT.population_exp10_geometry hx10
  obtain ⟨hy1423, hyupper, hxy, hsqrt, hlog⟩ :=
    RHFrontier.PNT.population_window_geometry hc.1 hc.2 hx10 hx24
  have hx1 : 1 ≤ x := by nlinarith only [hs140, sq_sqrt hx0.le]
  have hy1 : 1 ≤ x + c * sqrt x * log x := hx1.trans hxy
  have lowerX := (actual_theta_caps hPsi hTable hx (hxy.trans hyupper)).1
  have upperY := (actual_theta_caps hPsi hTable (hx.trans hxy) hyupper).2
  have sourceX : (1 / 20 : ℝ) * sqrt x < x - Chebyshev.theta x := by
    nlinarith only [lowerX, sqrt_pos.mpr hx0]
  have sourceY : x + c * sqrt x * log x -
      Chebyshev.theta (x + c * sqrt x * log x) ≤
        (39 / 20 : ℝ) * sqrt (x + c * sqrt x * log x) := by
    nlinarith only [upperY, sqrt_nonneg (x + c * sqrt x * log x)]
  have thetaLower : c * sqrt x * log x - (19 / 10 : ℝ) * sqrt x -
      (39 / 40 : ℝ) * c * log x <
      Chebyshev.theta (x + c * sqrt x * log x) - Chebyshev.theta x := by
    nlinarith only [sourceX, sourceY, hsqrt]
  have count := RH080.Estimates.theta_sub_le_open_count hx0.le hxy hy1
  change Chebyshev.theta (x + c * sqrt x * log x) - Chebyshev.theta x ≤
    (((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) + 1) *
      log (x + c * sqrt x * log x) at count
  have target0 : 0 ≤ ((8 / 9 : ℝ) * c - 18203 / 20000 +
      (21 / 5 : ℝ) / log x) * sqrt x + 1 := by
    have leading : 0 ≤ (8 / 9 : ℝ) * c - 18203 / 20000 := by linarith only [hc.1]
    have lognonneg : 0 ≤ log x := by linarith only [hL10]
    positivity
  have weight := mul_le_mul_of_nonneg_left hlog target0
  have algebra := RHFrontier.PNT.population_exp10_algebra hc.1 hc.2 hL10 hs140 hr
  by_contra denied
  have cardBound := le_of_not_gt denied
  have scaled := mul_le_mul_of_nonneg_right (add_le_add_right cardBound 1) (log_nonneg hy1)
  linarith only [thetaLower, count, scaled, weight, algebra]

/-- Same full real width-family, with the established tail unchanged. No
all-real1.95 or unproved integer-theta restriction is a hypothesis. -/
theorem full_family
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (tail : PrimeInterval.v4.optimized_strict_family) :
    ∀ c ∈ Icc (103 / 100 : ℝ) 16, ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x →
      ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
        ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) := by
  intro c hc x hx
  by_cases late : exp 24 ≤ x
  · exact tail c hc x late
  · exact finite_family hPsi hTable hc hx (le_of_not_ge late)

theorem density_one
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ}
    (hx : (10 : ℝ) ^ 10 ≤ x) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) := by
  have h := full_family hPsi hTable tail (343827 / 160000) (by norm_num) x hx
  have coefficient : (8 / 9 : ℝ) * (343827 / 160000) - 18203 / 20000 = 1 := by
    norm_num
  simpa only [coefficient] using h

theorem shifted_sqrt
    (hPsi : Buthe.v1.theorem_2_psi) (hTable : Buthe.v1.table_1_interval_bounds)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ}
    (hx : (10 : ℝ) ^ 10 ≤ x) :
    sqrt x < ((IEANTN.PrimeWindows.primesBetween x
      (x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x)).card : ℝ) := by
  obtain ⟨hx0, hL10, hs140, hr⟩ :=
    RHFrontier.PNT.population_exp10_geometry (exp10_le_onset.trans hx)
  have hL0 : 0 < log x := by linarith only [hL10]
  let c : ℝ := 343827 / 160000 - (189 / 40 : ℝ) / log x
  have hterm : (189 / 40 : ℝ) / log x ≤ 189 / 400 := by
    apply (div_le_iff₀ hL0).2
    linarith only [hL10]
  have ht0 : 0 ≤ (189 / 40 : ℝ) / log x := by positivity
  have hc : c ∈ Icc (103 / 100 : ℝ) 16 := by
    dsimp [c]
    constructor <;> linarith only [hterm, ht0]
  have h := full_family hPsi hTable tail c hc x hx
  have hcoef : (8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x = 1 := by
    dsimp [c]
    ring
  have hwidth : x + c * sqrt x * log x =
      x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x := by
    dsimp [c]
    field_simp [hL0.ne']
    <;> ring
  simpa only [hcoef, one_mul, hwidth] using h

end RHFrontier.A04.PopulationRepair


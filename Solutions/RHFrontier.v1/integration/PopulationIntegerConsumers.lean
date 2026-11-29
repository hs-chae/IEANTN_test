/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IntegerThetaPopulation
import PopulationSlack1423

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.PNT.IntegerRepair

theorem small_full (hTheta : IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family)
    {c : ℝ} (hc : c ∈ Icc (103 / 100 : ℝ) 3) {x : ℝ} (hx : 1423 ≤ x) :
    ((8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x (x + c * sqrt x * log x)).card : ℝ) := by
  by_cases late : exp 10 ≤ x
  · exact population_exp10_full_integer hTheta hLower tail c
      ⟨hc.1, by linarith only [hc.2]⟩ x late
  · exact Slack.finite (integer_theta_upper_slack hTheta) hLower hc hx (le_of_not_ge late)

theorem density_one (hTheta : IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
    (tail : PrimeInterval.v4.optimized_strict_family) {x : ℝ} (hx : 1423 ≤ x) :
    (1 + (21 / 5 : ℝ) / log x) * sqrt x <
      ((IEANTN.PrimeWindows.primesBetween x
        (x + (343827 / 160000 : ℝ) * sqrt x * log x)).card : ℝ) := by
  have h := small_full hTheta hLower tail
    (c := (343827 / 160000 : ℝ)) (by norm_num) hx
  have coefficient : (8 / 9 : ℝ) * (343827 / 160000) - 18203 / 20000 = 1 := by
    norm_num
  simpa only [coefficient] using h

theorem shifted_sqrt (hTheta : IntegerThetaUpper)
    (hLower : Buthe.v1.theorem_2_theta_lower)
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
  have h := small_full hTheta hLower tail hc hx
  have hcoef : (8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x = 1 := by
    dsimp [c]
    ring
  have hwidth : x + c * sqrt x * log x =
      x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x := by
    dsimp [c]
    field_simp [hL0.ne']
    <;> ring
  simpa only [hcoef, one_mul, hwidth] using h

end RHFrontier.PNT.IntegerRepair

#print axioms RHFrontier.PNT.IntegerRepair.small_full
#print axioms RHFrontier.PNT.IntegerRepair.density_one
#print axioms RHFrontier.PNT.IntegerRepair.shifted_sqrt

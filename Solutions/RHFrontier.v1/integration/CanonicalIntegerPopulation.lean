/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PopulationPrimeIndices
import PopulationIntegerConsumers
import IEANTN.Nodes.ButheIntegerInput.v1.Conclusions
import IEANTN.Nodes.PrimePopulationFrontier.v2.Conclusions
import IEANTN.Nodes.RHPrimeIndexFrontier.v2.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set

namespace PrimePopulationFrontier.v2
open RHFrontier.PNT

theorem challenge_full_family_exp10
    (hTheta : ButheIntegerInput.v1.theta_upper_integer)
    (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (hTail : PrimeInterval.v4.optimized_strict_family) : full_family_exp10 :=
  RHFrontier.PNT.population_exp10_full_integer hTheta hThetaLower hTail

theorem challenge_small_family1423
    (hTheta : ButheIntegerInput.v1.theta_upper_integer)
    (hThetaLower : Buthe.v1.theorem_2_theta_lower)
    (hFamily : full_family_exp10) : small_family1423 := by
  intro c hc x hx
  by_cases late : exp 10 ≤ x
  · exact hFamily c ⟨hc.1, hc.2.trans (by norm_num)⟩ x late
  · exact RHFrontier.PNT.Slack.finite (integer_theta_upper_slack hTheta)
      hThetaLower hc hx (le_of_not_ge late)

theorem challenge_density_one1423 (hFamily : small_family1423) : density_one1423 := by
  intro x hx
  have h := hFamily (343827 / 160000)
    (by norm_num : (343827 / 160000 : ℝ) ∈ Icc (103 / 100 : ℝ) 3) x hx
  norm_num at h
  exact h

theorem challenge_shifted_sqrt1423 (hFamily : small_family1423) : shifted_sqrt1423 := by
  intro x hx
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
  have h := hFamily c hc x hx
  have hcoef : (8 / 9 : ℝ) * c - 18203 / 20000 + (21 / 5 : ℝ) / log x = 1 := by
    dsimp [c]
    ring
  have hwidth : x + c * sqrt x * log x =
      x + (343827 / 160000 : ℝ) * sqrt x * log x - (189 / 40 : ℝ) * sqrt x := by
    dsimp [c]
    field_simp [hL0.ne']
    <;> ring
  simpa only [hcoef, one_mul, hwidth] using h

end PrimePopulationFrontier.v2

namespace RHPrimeIndexFrontier.v2

theorem challenge_shifted_block1423 (hWindow : PrimePopulationFrontier.v2.shifted_sqrt1423) :
    shifted_block1423 := by
  intro x hx m hm
  apply RHFrontier.PrimeIndices.quantile_open_of_card (by linarith only [hx])
  exact hm.trans_lt (hWindow x hx)

theorem challenge_growing_rank1423 (hBlock : shifted_block1423) : growing_rank1423 := by
  intro n j hp hj hjmax
  have hmN : j - 1 ≤ ⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ := by omega
  have hmR : ((j - 1 : ℕ) : ℝ) ≤ sqrt (Nat.nth Nat.Prime n : ℝ) :=
    (by exact_mod_cast hmN : ((j - 1 : ℕ) : ℝ) ≤
      (⌊sqrt (Nat.nth Nat.Prime n : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (sqrt_nonneg _))
  have h := hBlock _ hp (j - 1) hmR
  simp only [Nat.floor_natCast, RHContinuation.PrimeQuantiles.count_at_nth] at h
  have hindex : n + 1 + (j - 1) = n + j := by omega
  simpa only [hindex] using h

end RHPrimeIndexFrontier.v2

#print axioms PrimePopulationFrontier.v2.challenge_full_family_exp10
#print axioms PrimePopulationFrontier.v2.challenge_small_family1423
#print axioms PrimePopulationFrontier.v2.challenge_density_one1423
#print axioms PrimePopulationFrontier.v2.challenge_shifted_sqrt1423
#print axioms RHPrimeIndexFrontier.v2.challenge_shifted_block1423
#print axioms RHPrimeIndexFrontier.v2.challenge_growing_rank1423


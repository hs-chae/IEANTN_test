/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import ButheThetaMath
import ButheThetaVerified
import LichtmanPomeranceSigmaHalf

/-! Actual consumers of the source-executed C theta prefix words. No literature theta premise. -/
namespace ButheRepair.LichtmanPomerance.Actual
open Real MeasureTheory
open ButheRepair.ThetaPV

 theorem source_theta_2000_enclosure :
    (1939839170578 / 1000000000 : ℝ) ≤ Chebyshev.theta 2000 ∧
      Chebyshev.theta 2000 ≤ ((1939839170578 + 896 * 303) / 1000000000 : ℝ) := by
  have h := Model.ledger_bounds 2000 (by norm_num)
  rw [Verified.source_state2000.2.2] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

 theorem source_theta_2100_enclosure :
    (2046620252322 / 1000000000 : ℝ) ≤ Chebyshev.theta 2100 ∧
      Chebyshev.theta 2100 ≤ ((2046620252322 + 896 * 317) / 1000000000 : ℝ) := by
  have h := Model.ledger_bounds 2100 (by norm_num)
  rw [Verified.source_state2100.2.2] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

 theorem source_weighted_2000_2100 :
    (1271 / 25000 : ℝ) ≤ weightedLogPrimeSum 2000 2100 ∧
      weightedLogPrimeSum 2000 2100 ≤ (267 / 5000 : ℝ) := by
  exact selected_weighted_from_prefixes source_theta_2000_enclosure.1
    source_theta_2000_enclosure.2 source_theta_2100_enclosure.1 source_theta_2100_enclosure.2
    (by norm_num) (by norm_num)

 theorem source_sigma1_half_2000_2100 :
    (119 / 50 : ℝ) ≤ sigma1Block (1 / 2) 2000 2100 ∧
      sigma1Block (1 / 2) 2000 2100 ≤ (49 / 20 : ℝ) := by
  exact selected_sigma1_half_from_prefixes source_theta_2000_enclosure.1
    source_theta_2000_enclosure.2 source_theta_2100_enclosure.1 source_theta_2100_enclosure.2
    (by norm_num) (by norm_num)

/-- The94percent comparison consumes the proved integrals of the paper's actual formulas. -/
 theorem source_weighted_budget_gain :
    let L := (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / t)) +
      (2000 - Chebyshev.theta 2000 - 2 * Real.sqrt 2000) / 2000
    let U := (∫ t : ℝ in (2000 : ℝ)..2100, 1 / t) +
      (2000 - Chebyshev.theta 2000) / 2000
    L < (1271 / 25000 : ℝ) ∧ (267 / 5000 : ℝ) < U ∧
      100 * ((267 / 5000 : ℝ) - 1271 / 25000) < 6 * (U - L) := by
  have hl : (193983 / 100 : ℝ) ≤ Chebyshev.theta 2000 := by
    linarith [source_theta_2000_enclosure.1]
  have hu : Chebyshev.theta 2000 ≤ (193985 / 100 : ℝ) := by
    linarith [source_theta_2000_enclosure.2]
  dsimp only
  rw [published_lower_is_source_budget, published_upper_is_source_budget]
  exact ⟨(strict_budget_improvement hl hu).1, (strict_budget_improvement hl hu).2,
    width_reduction_over_94_percent hl hu⟩

/-- The96percent comparison is for a block of the paper's actual sigma1 saddle observable. -/
 theorem source_sigma1_budget_gain :
    let L := (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / Real.sqrt t)) +
      (2000 - Chebyshev.theta 2000 - 2 * Real.sqrt 2000) * (1 / Real.sqrt 2000)
    let U := (Real.sqrt 2000 / (Real.sqrt 2000 - 1)) *
      ((∫ t : ℝ in (2000 : ℝ)..2100, 1 / Real.sqrt t) +
        (2000 - Chebyshev.theta 2000) * (1 / Real.sqrt 2000))
    L < (119 / 50 : ℝ) ∧ (49 / 20 : ℝ) < U ∧
      100 * ((49 / 20 : ℝ) - 119 / 50) < 4 * (U - L) := by
  have hl : (193983 / 100 : ℝ) ≤ Chebyshev.theta 2000 := by
    linarith [source_theta_2000_enclosure.1]
  have hu : Chebyshev.theta 2000 ≤ (193985 / 100 : ℝ) := by
    linarith [source_theta_2000_enclosure.2]
  dsimp only
  rw [published_sigma_lower_is_source_budget, published_sigma_upper_is_source_budget]
  exact sigma_budget_strict_and_width hl hu

end ButheRepair.LichtmanPomerance.Actual

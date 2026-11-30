/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import LichtmanPomeranceRepair
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact identification of the displayed source Lemma4.1 budgets for f(t)=1/t. -/
namespace ButheRepair.LichtmanPomerance
open Real MeasureTheory

 theorem inv_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt x := by
  rw [Real.rpow_neg hx,
    ← Real.sqrt_eq_rpow, one_div]

 theorem source_lower_integral :
    (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / t)) =
      Real.log (21 / 20) - 2 / Real.sqrt 2000 + 2 / Real.sqrt 2100 := by
  have hzero : (0 : ℝ) ∉ Set.uIcc (2000 : ℝ) 2100 := by
    norm_num [Set.uIcc_of_le (show (2000 : ℝ) ≤ 2100 by norm_num)]
  have hpoint : ∀ t ∈ Set.uIcc (2000 : ℝ) 2100,
      (1 - 1 / Real.sqrt t) * (1 / t) = 1 / t - t ^ (-3 / 2 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by
      rw [Set.uIcc_of_le (show (2000 : ℝ) ≤ 2100 by norm_num)] at ht
      linarith [ht.1]
    have hp : t ^ (-3 / 2 : ℝ) = (1 / Real.sqrt t) * (1 / t) := by
      calc
        t ^ (-3 / 2 : ℝ) = t ^ ((-(1 / 2) : ℝ) + (-1 : ℝ)) := by congr 1; ring
        _ = t ^ (-(1 / 2) : ℝ) * t ^ (-1 : ℝ) := Real.rpow_add ht0 _ _
        _ = (1 / Real.sqrt t) * (1 / t) := by
          rw [inv_sqrt_rpow ht0.le, Real.rpow_neg_one]
          simp only [one_div]
    rw [hp]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t) volume 2000 2100 :=
    intervalIntegral.intervalIntegrable_one_div (fun t ht => ne_of_mem_of_not_mem ht hzero) continuousOn_id
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-3 / 2 : ℝ)) volume 2000 2100 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have heval := integral_rpow (a := (2000 : ℝ)) (b := (2100 : ℝ))
    (r := (-3 / 2 : ℝ)) (Or.inr ⟨by norm_num, hzero⟩)
  norm_num at heval
  rw [inv_sqrt_rpow (by norm_num), inv_sqrt_rpow (by norm_num)] at heval
  calc
    (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / t)) =
        ∫ t : ℝ in (2000 : ℝ)..2100, 1 / t - t ^ (-3 / 2 : ℝ) :=
      intervalIntegral.integral_congr hpoint
    _ = Real.log (21 / 20) - 2 / Real.sqrt 2000 + 2 / Real.sqrt 2100 := by
      rw [intervalIntegral.integral_sub hi hp,
        integral_one_div_of_pos (by norm_num) (by norm_num)]
      norm_num
      rw [heval]
      ring

/-- Exactly the source Lemma4.1 upper expression, with the endpoint retained. -/
 theorem published_upper_is_source_budget (theta0 : ℝ) :
    (∫ t : ℝ in (2000 : ℝ)..2100, 1 / t) + (2000 - theta0) / 2000 =
      publishedUpper theta0 := by
  rw [integral_one_div_of_pos (by norm_num) (by norm_num)]
  norm_num [publishedUpper]

/-- Exactly the source Lemma4.1 lower expression, including its endpoint allowance. -/
 theorem published_lower_is_source_budget (theta0 : ℝ) :
    (∫ t : ℝ in (2000 : ℝ)..2100, (1 - 1 / Real.sqrt t) * (1 / t)) +
      (2000 - theta0 - 2 * Real.sqrt 2000) / 2000 = publishedLower theta0 := by
  rw [source_lower_integral]
  have hs0 : 0 < Real.sqrt (2000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have heq : (2 * Real.sqrt (2000 : ℝ)) / 2000 = 2 / Real.sqrt 2000 := by
    apply (div_eq_div_iff (by norm_num) hs0.ne').2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2000 by norm_num)]
  rw [show (2000 - theta0 - 2 * Real.sqrt (2000 : ℝ)) / 2000 =
    (2000 - theta0) / 2000 - (2 * Real.sqrt (2000 : ℝ)) / 2000 by ring, heq]
  dsimp [publishedLower]
  ring

end ButheRepair.LichtmanPomerance

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import ReciprocalMertensConsumers
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real

/-- Full Prop15 benchmark with refined Schoenfeld L(L−2) and BOTH sharp
published Lemma21 masses, including m2=.0014591. The improved theorem does not
assume this additional m2 source fact; this coefficient is used for comparison. -/
noncomputable def paperCurve (x : ℝ) : ℝ :=
  (log x - 2) / (8 * π * sqrt x) +
    ((log x + 1) / (log x) ^ 2) * (0.04620999 / sqrt x) +
    ((log x + 4) / (log x) ^ 3) * (0.0014591 / sqrt x) + remainder x

noncomputable def paperGain (x : ℝ) : ℝ :=
  ((log (log x) - 2) / (8 * π) -
    (0.04620999 - 0.0014591) * (log x + 4) / (log x) ^ 3) / sqrt x

theorem exact_paper_gain (x : ℝ) :
    paperCurve x - curve (log (log x)) x = paperGain x := by
  unfold paperCurve curve massRemainder paperGain
  ring

theorem loglog_gt_three {x : ℝ} (hL : 35 ≤ log x) : 3 < log (log x) := by
  have he : exp (3 : ℝ) = (exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hp : (exp 1) ^ 3 < (3 : ℝ) ^ 3 := by
    gcongr
    exact exp_one_lt_three
  have he3 : exp (3 : ℝ) < 27 := by rw [he]; nlinarith only [hp]
  have h := log_lt_log (exp_pos (3 : ℝ)) (show exp (3 : ℝ) < log x by linarith)
  simpa using h

theorem paper_gain_positive {x : ℝ} (hx : 0 < x) (hL : 35 ≤ log x) :
    0 < paperGain x := by
  have hL0 : 0 < log x := by linarith only [hL]
  have hcube : 100 * (log x + 4) ≤ (log x) ^ 3 := by
    have hs : 1225 ≤ (log x) ^ 2 := by nlinarith only [hL]
    have hp := mul_le_mul_of_nonneg_right hs hL0.le
    nlinarith only [hp, hL]
  have hfrac : (log x + 4) / (log x) ^ 3 ≤ (1 / 100 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < (log x) ^ 3)).mpr
    nlinarith only [hcube]
  have hpen : (0.04620999 - 0.0014591) * (log x + 4) / (log x) ^ 3 ≤
      (1 / 100 : ℝ) := by
    calc (0.04620999 - 0.0014591) * (log x + 4) / (log x) ^ 3 =
        (0.04620999 - 0.0014591) * ((log x + 4) / (log x) ^ 3) := by ring
      _ ≤ (0.04620999 - 0.0014591) * (1 / 100) :=
        mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hlead : (1 / 32 : ℝ) < (log (log x) - 2) / (8 * π) := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)
      (by positivity : 0 < 8 * π)).mpr
    nlinarith [loglog_gt_three hL, Real.pi_lt_d4]
  unfold paperGain
  exact div_pos (by linarith only [hlead, hpen]) (sqrt_pos.mpr hx)

/-- Actual source-conditional λ conclusion is below the complete finer
published-m2 benchmark, on the whole real logx≥35 ray. No best-known claim. -/
theorem actual_below_finer_paper_curve (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 2657 ≤ x) (hL : 35 ≤ log x) :
    |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x ∧
      curve (log (log x)) x < paperCurve x := by
  obtain ⟨hbase, _⟩ := actual_improved h15 h21 hLN hRH hx hL
  have hp := paper_gain_positive (by linarith only [hx]) hL
  rw [← exact_paper_gain] at hp
  exact ⟨hbase, by linarith only [hp]⟩

#print axioms RHFrontier.ReciprocalMertens.exact_paper_gain
#print axioms RHFrontier.ReciprocalMertens.loglog_gt_three
#print axioms RHFrontier.ReciprocalMertens.paper_gain_positive
#print axioms RHFrontier.ReciprocalMertens.actual_below_finer_paper_curve
end RHFrontier.ReciprocalMertens

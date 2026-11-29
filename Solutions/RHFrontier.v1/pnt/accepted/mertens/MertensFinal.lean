/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import MatchedMertens
import MertensDirectComparison

noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real

theorem onset {x : ℝ} (hx : exp 35 ≤ x) :
    2300000000 ≤ x ∧ 35 ≤ log x := by
  have he : exp (35 : ℝ) = (exp 1) ^ 35 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hp : (2 : ℝ) ^ 35 ≤ (exp 1) ^ 35 := by
    gcongr
    exact Real.exp_one_gt_two.le
  have hnum : (2300000000 : ℝ) ≤ exp 35 := by
    rw [he]
    norm_num at hp ⊢
    linarith only [hp]
  exact ⟨hnum.trans hx, by simpa using log_le_log (exp_pos (35 : ℝ)) hx⟩

/-- One actual observable and two full published-method benchmarks on the whole
real e35 ray. The two external analytic source hypotheses and existing mass
source remain explicit; this is not an unconditional RH-only Lean proof. -/
theorem actual_full_portfolio (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : exp 35 ≤ x) :
    |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x ∧
      curve (log (log x)) x < min (paperCurve x) (3 * log x / (8 * π * sqrt x)) := by
  obtain ⟨hx0, hL⟩ := onset hx
  obtain ⟨hbase, hp⟩ := actual_below_finer_paper_curve h15 h21 hLN hRH
    (by linarith only [hx0]) hL
  have hd := below_direct_lee_nosal (by linarith only [hx0]) hL
  exact ⟨hbase, lt_min hp hd⟩

/-- The full improvement over the sharper paper-m2 benchmark is retained, not
just an asymptotic leading coefficient or a comparison against an obsolete leaf. -/
theorem exact_positive_paper_gain {x : ℝ} (hx : exp 35 ≤ x) :
    paperCurve x - curve (log (log x)) x = paperGain x ∧ 0 < paperGain x := by
  exact ⟨exact_paper_gain x, paper_gain_positive ((exp_pos 35).trans_le hx) (onset hx).2⟩

#print axioms RHFrontier.ReciprocalMertens.onset
#print axioms RHFrontier.ReciprocalMertens.actual_full_portfolio
#print axioms RHFrontier.ReciprocalMertens.exact_positive_paper_gain
end RHFrontier.ReciprocalMertens

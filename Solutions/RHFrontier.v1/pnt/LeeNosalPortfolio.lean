/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import EnvelopeComparison
import IEANTN.Nodes.RHSmoothing.v3.Conclusions

/-! The complete Lee--Nosal two-theorem portfolio is compared pointwise on
Box's exact old real ray. Actual-function conclusions consume Box explicitly;
no unproved analytic provider is smuggled in as RH alone. -/
namespace RHFrontier.PNT
open Real

theorem log_square_le_self {L : ℝ} (hL : 1 ≤ L) : (log L) ^ 2 ≤ L := by
  have Lpos : 0 < L := by linarith only [hL]
  have logNonneg : 0 ≤ log L := log_nonneg hL
  let u : ℝ := log L / 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have taylor := sum_le_exp_of_nonneg hu 3
  norm_num [Finset.sum_range_succ] at taylor
  have expLower : log L ≤ exp u := by
    have square := sq_nonneg (u - 1)
    dsimp [u] at taylor square ⊢
    nlinarith only [taylor, square]
  have expsq : (exp u) ^ 2 = L := by
    calc
      (exp u) ^ 2 = exp (u + u) := by rw [pow_two, ← exp_add]
      _ = exp (log L) := by congr 1; dsimp [u]; ring
      _ = L := exp_log Lpos
  have squares := pow_le_pow_left₀ logNonneg expLower 2
  rwa [expsq] at squares

#print axioms log_square_le_self

theorem box_strictly_below_lee_nosal_one {L : ℝ} (hL : 35 ≤ L) :
    IEANTN.RHOcticEvolution.boxBound L + 2 < leeNosalOne L := by
  obtain ⟨logLower, logUpper⟩ := log_bounds_after_35 hL
  have Lpos : 0 < L := by linarith only [hL]
  have Lnonneg : 0 ≤ L := Lpos.le
  have logNonneg : 0 ≤ log L := by linarith only [logLower]
  have aNonneg : 0 ≤ log 2 := log_nonneg (by norm_num)
  have aUpper : log 2 ≤ (1 : ℝ) := by linarith [log_two_lt_d9]
  have piLower : (3 : ℝ) ≤ π := by linarith [pi_gt_d2]
  have piUpper : π ≤ (4 : ℝ) := by linarith [pi_lt_d4]
  have pmain := mul_le_mul_of_nonneg_right piLower Lnonneg
  have amain := mul_le_mul_of_nonneg_right aUpper Lnonneg
  have plog : π * log L ≤ L / 2 := by
    have upper := mul_le_mul_of_nonneg_right piUpper logNonneg
    linarith only [upper, logUpper]
  have aLog := mul_nonneg aNonneg logNonneg
  have logsq := log_square_le_self (by linarith : 1 ≤ L)
  have identity : 8 * π *
      (leeNosalOne L - IEANTN.RHOcticEvolution.boxBound L - 2) =
      ((493 / 50 : ℝ) * π - 4 * log 2 - 4) * L -
        (293 / 25 : ℝ) * π * log L - 4 * (log L) ^ 2 + 8 * log 2 * log L -
          8 * (70871 / 100000 : ℝ) - (428 / 25 : ℝ) * π := by
    unfold leeNosalOne IEANTN.RHOcticEvolution.boxBound
      IEANTN.RHSmoothing.envelope IEANTN.RHSmoothing.v
    field_simp [Lpos.ne']
    <;> ring
  have positive : 0 < 8 * π *
      (leeNosalOne L - IEANTN.RHOcticEvolution.boxBound L - 2) := by
    rw [identity]
    nlinarith only [pmain, amain, plog, aLog, logsq, hL, piUpper]
  have difference : 0 < leeNosalOne L - IEANTN.RHOcticEvolution.boxBound L - 2 :=
    (mul_pos_iff_of_pos_left (by positivity : 0 < 8 * π)).mp positive
  linarith only [difference]

#print axioms box_strictly_below_lee_nosal_one

/-- Complete two-theorem portfolio, so neither Lee--Nosal branch is omitted. -/
theorem box_strictly_below_lee_nosal_portfolio {L : ℝ} (hL : 35 ≤ L) :
    IEANTN.RHOcticEvolution.boxBound L + 2 < min (leeNosalOne L) (leeNosalTwo L) := by
  exact lt_min (box_strictly_below_lee_nosal_one hL) (box_strictly_below_lee_nosal_two hL)

/-- Actual Chebyshev consumer, retaining the precise Box source contract.
The theorem is conditional on that provider, rather than relabeling its still
literature-backed analytic inputs as a closed ordinary-RH theorem. -/
theorem actual_psi_below_lee_nosal_portfolio (box : RHSmoothing.v3.box_psi)
    {x : ℝ} (hx : exp 35 ≤ x) :
    |Chebyshev.psi x - x| + 2 * sqrt x <
      sqrt x * min (leeNosalOne (log x)) (leeNosalTwo (log x)) := by
  have hx0 : 0 < x := (exp_pos 35).trans_le hx
  have hL : 35 ≤ log x := by simpa using log_le_log (exp_pos 35) hx
  have gain := mul_lt_mul_of_pos_left (box_strictly_below_lee_nosal_portfolio hL)
    (sqrt_pos.mpr hx0)
  have actual := box x hx
  nlinarith only [actual, gain]

#print axioms box_strictly_below_lee_nosal_portfolio
#print axioms actual_psi_below_lee_nosal_portfolio

end RHFrontier.PNT

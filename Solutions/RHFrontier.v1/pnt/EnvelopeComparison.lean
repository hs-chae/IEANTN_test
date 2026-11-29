/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.RHOcticEvolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exact comparison with Lee--Nosal, arXiv:2312.05628v4, Theorems 1.1/1.2.
This module compares mathematical functions, not the validity of a literature
predicate. Its actual-psi consumers explicitly require the selected provider.
It does not claim that a source-conditional Box theorem is an RH-only proof. -/

namespace RHFrontier.PNT

open Real

noncomputable def leeNosalOne (L : ℝ) : ℝ :=
  L * (L / (8 * π) - (1 / (2 * π) + (293 / 200 : ℝ) / L) * log L + 493 / 400)

noncomputable def leeNosalTwo (L : ℝ) : ℝ := L * (L - log L) / (8 * π)

theorem log_bounds_after_35 {L : ℝ} (hL : 35 ≤ L) :
    (17 / 5 : ℝ) ≤ log L ∧ log L ≤ L / 8 := by
  have hLpos : 0 < L := by linarith
  have h32 : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, log_pow]
    norm_num
  have monotone := log_le_log (by norm_num : (0 : ℝ) < 32)
    (show (32 : ℝ) ≤ L by linarith)
  have tangent := log_le_sub_one_of_pos (show (0 : ℝ) < L / 32 by positivity)
  rw [log_div hLpos.ne' (by norm_num : (32 : ℝ) ≠ 0), h32] at tangent
  rw [h32] at monotone
  constructor
  · linarith [log_two_gt_d9]
  · linarith [log_two_lt_d9]

#print axioms log_bounds_after_35

theorem box_strictly_below_lee_nosal_two {L : ℝ} (hL : 35 ≤ L) :
    IEANTN.RHOcticEvolution.boxBound L + 2 < leeNosalTwo L := by
  obtain ⟨logLower, logUpper⟩ := log_bounds_after_35 hL
  have Lnonneg : 0 ≤ L := by linarith
  have logNonneg : 0 ≤ log L := by linarith
  have aNonneg : 0 ≤ log 2 := log_nonneg (by norm_num)
  have aUpper : log 2 ≤ (7 / 10 : ℝ) := by linarith [log_two_lt_d9]
  have quad : 4 * (log L) ^ 2 ≤ (L / 2) * log L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr logUpper) logNonneg]
  have mainLog : (17 / 5 : ℝ) * L ≤ L * log L :=
    by nlinarith [mul_nonneg Lnonneg (sub_nonneg.mpr logLower)]
  have aMain : 4 * (log 2 + 1) * L ≤ (34 / 5 : ℝ) * L :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr aUpper) Lnonneg]
  have aLog : 0 ≤ log 2 * log L := mul_nonneg aNonneg logNonneg
  have identity : 8 * π *
      (leeNosalTwo L - IEANTN.RHOcticEvolution.boxBound L - 2) =
      3 * L * log L - 4 * (log L) ^ 2 - 4 * (log 2 + 1) * L +
        8 * log 2 * log L - 8 * (70871 / 100000 : ℝ) - (428 / 25 : ℝ) * π := by
    unfold leeNosalTwo IEANTN.RHOcticEvolution.boxBound
      IEANTN.RHSmoothing.envelope IEANTN.RHSmoothing.v
    field_simp
    <;> ring
  have positive : 0 < 8 * π *
      (leeNosalTwo L - IEANTN.RHOcticEvolution.boxBound L - 2) := by
    rw [identity]
    nlinarith [pi_lt_d4]
  have difference : 0 < leeNosalTwo L - IEANTN.RHOcticEvolution.boxBound L - 2 :=
    (mul_pos_iff_of_pos_left (by positivity : 0 < 8 * π)).mp positive
  linarith

#print axioms box_strictly_below_lee_nosal_two

end RHFrontier.PNT

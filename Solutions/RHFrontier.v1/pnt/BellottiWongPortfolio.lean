/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.BellottiWongZeroCount.v1.Conclusions
import IEANTN.Nodes.ZeroCountEnvelope.v1.Conclusions
import Mathlib

/-! Bellotti--Wong arXiv2412.15470v2 (latest checked 2026-11-28),
Corollary1.3 PDFp3. All four logarithmic branches and the unshifted source
center are preserved. Published numerical constants remain source hypotheses.
The conditional comparisons and center transfers below are kernel proofs. -/
namespace RHFrontier.PNT.BWPortfolio
open Real

noncomputable def corFirst (L : ℝ) : ℝ :=
  (2471 / 20000 : ℝ) * L + min ((3391 / 50000 : ℝ) * log L + 156449 / 25000)
    ((97933 / 100000 : ℝ) * log L + 102927 / 50000)

noncomputable def corSecond (L : ℝ) : ℝ :=
  (4183 / 25000 : ℝ) * L + min ((8633 / 50000 : ℝ) * log L + 98167 / 50000)
    ((161679 / 100000 : ℝ) * log L + 140271 / 100000)

def SourceCorollary13 : Prop := ∀ T : ℝ, exp 1 ≤ T →
  |ZeroCount.v1.zetaNClosed T - BellottiWongZeroCount.v1.mainWithoutConstant T| ≤ corFirst (log T) ∧
    |ZeroCount.v1.zetaNClosed T - BellottiWongZeroCount.v1.mainWithoutConstant T| ≤ corSecond (log T)

noncomputable def rosser (L : ℝ) : ℝ := (1 / 5 : ℝ) * L + 2

noncomputable def upper (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bwFirstAllowance L - 7 / 4)
    (min (ZeroCountEnvelope.v1.bwSecondAllowance L - 7 / 4)
      (min (corFirst L - 7 / 8) (corSecond L - 7 / 8))))

noncomputable def lower (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bwFirstAllowance L)
    (min (ZeroCountEnvelope.v1.bwSecondAllowance L)
      (min (corFirst L + 7 / 8) (corSecond L + 7 / 8))))

noncomputable def remainder (T : ℝ) : ℝ := ZeroCount.v1.zetaNClosed T - ZeroCount.v1.rvmMain T

theorem actual_signed_envelope (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first) (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : SourceCorollary13) {T : ℝ} (hT : exp 1 ≤ T) :
    -lower (log T) ≤ remainder T ∧ remainder T ≤ upper (log T) := by
  have one : 1 ≤ T := by linarith [add_one_le_exp (1 : ℝ)]
  have centered : ZeroCount.v1.rvmMain T =
      BellottiWongZeroCount.v1.mainWithoutConstant T + 7 / 8 := rfl
  have r := abs_le.mp (hRosser T one)
  rw [centered] at r
  have f := abs_le.mp (hFirst T hT)
  have s := abs_le.mp (hSecond T hT)
  have c1 := abs_le.mp (hCor T hT).1
  have c2 := abs_le.mp (hCor T hT).2
  constructor
  · have negative : -remainder T ≤ lower (log T) := by
      unfold lower
      refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
      all_goals
        dsimp [remainder, rosser, ZeroCountEnvelope.v1.bwFirstAllowance,
          ZeroCountEnvelope.v1.bwSecondAllowance]
        rw [centered]
        linarith only [r.1, f.1, s.1, c1.1, c2.1]
    linarith only [negative]
  · unfold upper
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    all_goals
      dsimp [remainder, rosser, ZeroCountEnvelope.v1.bwFirstAllowance,
        ZeroCountEnvelope.v1.bwSecondAllowance]
      rw [centered]
      linarith only [r.2, f.2, s.2, c1.2, c2.2]

#print axioms actual_signed_envelope

theorem upper_le_rosser (L : ℝ) : upper L ≤ rosser L := min_le_left _ _
theorem lower_le_rosser (L : ℝ) : lower L ≤ rosser L := min_le_left _ _

theorem upper_le_corSecond (L : ℝ) : upper L ≤ corSecond L - 7 / 8 := by
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))

theorem log_le_13_fourths {L : ℝ} (hL : 20 ≤ L) (hL25 : L ≤ 25) :
    log L ≤ (13 / 4 : ℝ) := by
  have taylor := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 4) 12
  norm_num [Finset.sum_range_succ] at taylor
  have e25 : (25 : ℝ) ≤ exp (13 / 4 : ℝ) := by linarith only [taylor]
  have monotone := log_le_log (by linarith only [hL] : 0 < L) (hL25.trans e25)
  simpa using monotone

/-- A uniform real band, rather than sampled zero heights. -/
theorem upper_strict_band {L : ℝ} (hL : 20 ≤ L) (hL25 : L ≤ 25) :
    upper L + (3 / 5 : ℝ) <
      min (ZeroCountEnvelope.v1.bptAllowance L)
        (min (ZeroCountEnvelope.v1.bwFirstAllowance L) (ZeroCountEnvelope.v1.bwSecondAllowance L)) := by
  have logNonneg : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have first : ZeroCountEnvelope.v1.bptAllowance L < ZeroCountEnvelope.v1.bwFirstAllowance L := by
    unfold ZeroCountEnvelope.v1.bptAllowance ZeroCountEnvelope.v1.bwFirstAllowance
    linarith only [logNonneg, hL25]
  have second : ZeroCountEnvelope.v1.bptAllowance L < ZeroCountEnvelope.v1.bwSecondAllowance L := by
    unfold ZeroCountEnvelope.v1.bptAllowance ZeroCountEnvelope.v1.bwSecondAllowance
    linarith only [logNonneg, hL25]
  rw [min_eq_left (le_min first.le second.le)]
  have sourceBranch : corSecond L ≤ (4183 / 25000 : ℝ) * L +
      ((8633 / 50000 : ℝ) * log L + 98167 / 50000) := by
    unfold corSecond
    exact add_le_add le_rfl (min_le_left _ _)
  have selected := upper_le_corSecond L
  have logUpper := log_le_13_fourths hL hL25
  unfold ZeroCountEnvelope.v1.bptAllowance
  linarith only [sourceBranch, selected, logUpper, hL]

#print axioms upper_strict_band

/-- Actual closed zero count on the nontrivial band exp20 through exp25. -/
theorem actual_upper_strict_band (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first) (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : SourceCorollary13) {T : ℝ} (hT : exp 1 ≤ T)
    (hL : 20 ≤ log T) (hL25 : log T ≤ 25) :
    remainder T + (3 / 5 : ℝ) <
      min (ZeroCountEnvelope.v1.bptAllowance (log T))
        (min (ZeroCountEnvelope.v1.bwFirstAllowance (log T))
          (ZeroCountEnvelope.v1.bwSecondAllowance (log T))) := by
  have actual := (actual_signed_envelope hRosser hFirst hSecond hCor hT).2
  have comparison := upper_strict_band hL hL25
  linarith only [actual, comparison]

#print axioms actual_upper_strict_band

/-- Comparator already recovers the correct signed7/8 center and includes BPT. -/
noncomputable def previousSignedUpper (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bptAllowance L)
    (min (ZeroCountEnvelope.v1.bwFirstAllowance L - 7 / 4)
      (ZeroCountEnvelope.v1.bwSecondAllowance L - 7 / 4)))

/-- The Corollary1.3 contribution still wins after matching the old center. -/
theorem corollary13_strict_gain {L : ℝ} (hL : 20 ≤ L) (hL25 : L ≤ 25) :
    upper L + (1 / 4 : ℝ) < previousSignedUpper L := by
  have logNonneg : 0 ≤ log L := log_nonneg (by linarith only [hL])
  have logUpper := log_le_13_fourths hL hL25
  have sourceBranch : corSecond L ≤ (4183 / 25000 : ℝ) * L +
      ((8633 / 50000 : ℝ) * log L + 98167 / 50000) := by
    unfold corSecond
    exact add_le_add le_rfl (min_le_left _ _)
  have selected := upper_le_corSecond L
  unfold previousSignedUpper
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
  all_goals
    dsimp [rosser, ZeroCountEnvelope.v1.bptAllowance,
      ZeroCountEnvelope.v1.bwFirstAllowance, ZeroCountEnvelope.v1.bwSecondAllowance]
    linarith only [sourceBranch, selected, logUpper, logNonneg, hL, hL25]

#print axioms corollary13_strict_gain

end RHFrontier.PNT.BWPortfolio

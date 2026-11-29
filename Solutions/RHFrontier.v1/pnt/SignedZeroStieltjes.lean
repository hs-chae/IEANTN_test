/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BellottiWongPortfolio
import BPTZeroCount

/-! Actual multiplicity-weighted finite zero sums consume the new signed
source portfolio. The generic finite Stieltjes identity requires no BPT source
bound; its source module is reused only for that proved exact identity. -/
namespace RHFrontier.PNT.BWPortfolio
open Real Set MeasureTheory

noncomputable def weightedBudget (U V : ℝ → ℝ) (φ φ' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, φ t * RHLimit.BPTZeroCount.density t) +
    φ b * U (log b) + φ a * V (log a) +
      ∫ t in a..b, max 0 (-φ' t) * U (log t) + max 0 (φ' t) * V (log t)

theorem envelopes_continuousAt {T : ℝ} (hT : exp 1 ≤ T) :
    ContinuousAt (fun t : ℝ => upper (log t)) T ∧
      ContinuousAt (fun t : ℝ => lower (log t)) T ∧
        ContinuousAt (fun t : ℝ => rosser (log t)) T := by
  have hT0 : 0 < T := (exp_pos 1).trans_le hT
  have hlog1 : 1 ≤ log T := by simpa using log_le_log (exp_pos 1) hT
  have hlog0 : 0 < log T := by linarith only [hlog1]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp [upper, lower, rosser, corFirst, corSecond,
      ZeroCountEnvelope.v1.bwFirstAllowance, ZeroCountEnvelope.v1.bwSecondAllowance]
    fun_prop (disch := positivity)

/-- General signed Stieltjes bound for actual zeros, including oscillatory C1 weights. -/
theorem actual_weighted_zero_upper (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first) (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : SourceCorollary13) {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    {φ φ' : ℝ → ℝ} (hd : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (uIcc a b)) (hφa : 0 ≤ φ a) (hφb : 0 ≤ φ b) :
    IEANTN.zetaZeroesSum Set.univ (Ioc a b) (fun ρ => φ ρ.im) ≤
      weightedBudget upper lower φ φ' a b := by
  have ha0 : 0 < a := (exp_pos 1).trans_le ha
  have ha1 : 1 ≤ a := by linarith [add_one_le_exp (1 : ℝ)]
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht
    exact ha0.trans_le ht.1
  have domain (t : ℝ) (ht : t ∈ uIcc a b) : exp 1 ≤ t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans ht.1
  have hU : ContinuousOn (fun t : ℝ => upper (log t)) (uIcc a b) :=
    fun t ht => ((envelopes_continuousAt (domain t ht)).1).continuousWithinAt
  have hV : ContinuousOn (fun t : ℝ => lower (log t)) (uIcc a b) :=
    fun t ht => ((envelopes_continuousAt (domain t ht)).2.1).continuousWithinAt
  have mainC : ContinuousOn ZeroCount.v1.rvmMain (uIcc a b) :=
    fun t ht => (RHLimit.BPTZeroCount.main_hasDerivAt (hp t ht)).continuousAt.continuousWithinAt
  have countInt := RHContinuation.ZeroCountIntegral.count_integrable ha0.le hab
  have qInt : IntervalIntegrable (fun t : ℝ => φ' t * remainder t) volume a b :=
    (countInt.sub mainC.intervalIntegrable).continuousOn_mul hc
  have kC : ContinuousOn (fun t : ℝ =>
      max 0 (-φ' t) * upper (log t) + max 0 (φ' t) * lower (log t)) (uIcc a b) :=
    ((continuousOn_const.sup hc.neg).mul hU).add ((continuousOn_const.sup hc).mul hV)
  have integralBound : -(∫ t in a..b, φ' t * remainder t) ≤
      ∫ t in a..b, max 0 (-φ' t) * upper (log t) + max 0 (φ' t) * lower (log t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab qInt.neg kC.intervalIntegrable
    intro t ht
    change -(φ' t * remainder t) ≤
      max 0 (-φ' t) * upper (log t) + max 0 (φ' t) * lower (log t)
    have pointBounds := actual_signed_envelope hRosser hFirst hSecond hCor (ha.trans ht.1)
    by_cases positive : 0 ≤ φ' t
    · rw [max_eq_left (by linarith : -φ' t ≤ 0), max_eq_right positive]
      have multiplied := mul_le_mul_of_nonneg_left pointBounds.1 positive
      nlinarith only [multiplied]
    · have nonpos : φ' t ≤ 0 := le_of_not_ge positive
      rw [max_eq_right (by linarith : 0 ≤ -φ' t), max_eq_left nonpos]
      have multiplied := mul_le_mul_of_nonneg_left pointBounds.2 (by linarith : 0 ≤ -φ' t)
      nlinarith only [multiplied]
  have atA := actual_signed_envelope hRosser hFirst hSecond hCor ha
  have atB := actual_signed_envelope hRosser hFirst hSecond hCor (ha.trans hab)
  have endpointA := mul_le_mul_of_nonneg_left atA.1 hφa
  have endpointB := mul_le_mul_of_nonneg_left atB.2 hφb
  have exactIdentity := RHLimit.BPTZeroCount.finite_remainder ha1 hab hd hc
  change IEANTN.zetaZeroesSum Set.univ (Ioc a b) (fun ρ => φ ρ.im) -
    (∫ t in a..b, φ t * RHLimit.BPTZeroCount.density t) =
      φ b * remainder b - φ a * remainder a - ∫ t in a..b, φ' t * remainder t at exactIdentity
  unfold weightedBudget
  linarith only [exactIdentity, endpointA, endpointB, integralBound]

#print axioms actual_weighted_zero_upper

theorem derivative_integral_nonloss {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    {d : ℝ → ℝ} (hc : ContinuousOn d (uIcc a b)) :
    (∫ t in a..b, max 0 (-d t) * upper (log t) + max 0 (d t) * lower (log t)) ≤
      ∫ t in a..b, max 0 (-d t) * rosser (log t) + max 0 (d t) * rosser (log t) := by
  have domain (t : ℝ) (ht : t ∈ uIcc a b) : exp 1 ≤ t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans ht.1
  have hU : ContinuousOn (fun t : ℝ => upper (log t)) (uIcc a b) :=
    fun t ht => ((envelopes_continuousAt (domain t ht)).1).continuousWithinAt
  have hV : ContinuousOn (fun t : ℝ => lower (log t)) (uIcc a b) :=
    fun t ht => ((envelopes_continuousAt (domain t ht)).2.1).continuousWithinAt
  have hR : ContinuousOn (fun t : ℝ => rosser (log t)) (uIcc a b) :=
    fun t ht => ((envelopes_continuousAt (domain t ht)).2.2).continuousWithinAt
  have hn : ContinuousOn (fun t : ℝ => max 0 (-d t)) (uIcc a b) :=
    continuousOn_const.sup hc.neg
  have hp : ContinuousOn (fun t : ℝ => max 0 (d t)) (uIcc a b) :=
    continuousOn_const.sup hc
  apply intervalIntegral.integral_mono_on hab
    (((hn.mul hU).add (hp.mul hV)).intervalIntegrable)
    (((hn.mul hR).add (hp.mul hR)).intervalIntegrable)
  intro t _
  exact add_le_add
    (mul_le_mul_of_nonneg_left (upper_le_rosser (log t)) (le_max_left _ _))
    (mul_le_mul_of_nonneg_left (lower_le_rosser (log t)) (le_max_left _ _))

#print axioms derivative_integral_nonloss

theorem weighted_budget_nonloss {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    {φ d : ℝ → ℝ} (hc : ContinuousOn d (uIcc a b)) (hφa : 0 ≤ φ a) (hφb : 0 ≤ φ b) :
    weightedBudget upper lower φ d a b ≤ weightedBudget rosser rosser φ d a b := by
  have atA := mul_le_mul_of_nonneg_left (lower_le_rosser (log a)) hφa
  have atB := mul_le_mul_of_nonneg_left (upper_le_rosser (log b)) hφb
  have integral := derivative_integral_nonloss ha hab hc
  unfold weightedBudget
  linarith only [atA, atB, integral]

theorem weighted_budget_strict_band {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hb20 : 20 ≤ log b) (hb25 : log b ≤ 25) {φ d : ℝ → ℝ}
    (hc : ContinuousOn d (uIcc a b)) (hφa : 0 ≤ φ a) (hφb : 0 < φ b) :
    weightedBudget upper lower φ d a b + φ b / 4 < weightedBudget rosser rosser φ d a b := by
  have toRosser : previousSignedUpper (log b) ≤ rosser (log b) := by
    unfold previousSignedUpper
    exact min_le_left _ _
  have band := (corollary13_strict_gain hb20 hb25).trans_le toRosser
  have atB := mul_lt_mul_of_pos_left band hφb
  have atA := mul_le_mul_of_nonneg_left (lower_le_rosser (log a)) hφa
  have integral := derivative_integral_nonloss ha hab hc
  unfold weightedBudget
  linarith only [atA, atB, integral]

/-- The comparator is exactly the classical absolute-derivative Rosser budget. -/
theorem rosser_budget_as_absolute (φ d : ℝ → ℝ) (a b : ℝ) :
    weightedBudget rosser rosser φ d a b =
      (∫ t in a..b, φ t * RHLimit.BPTZeroCount.density t) +
        φ b * rosser (log b) + φ a * rosser (log a) + ∫ t in a..b, |d t| * rosser (log t) := by
  unfold weightedBudget
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change max 0 (-d t) * rosser (log t) + max 0 (d t) * rosser (log t) =
    |d t| * rosser (log t)
  by_cases positive : 0 ≤ d t
  · rw [max_eq_left (by linarith : -d t ≤ 0), max_eq_right positive, abs_of_nonneg positive]
    ring
  · have nonpos : d t ≤ 0 := le_of_not_ge positive
    rw [max_eq_right (by linarith : 0 ≤ -d t), max_eq_left nonpos, abs_of_nonpos nonpos]
    ring

#print axioms weighted_budget_nonloss
#print axioms weighted_budget_strict_band
#print axioms rosser_budget_as_absolute

/-- A complete source-conditional actual-zero improvement, not merely a comparison of scalar functions. -/
theorem actual_weighted_zero_improves (hRosser : ZeroCount.v1.rvm_error_bound)
    (hFirst : BellottiWongZeroCount.v1.bound_first) (hSecond : BellottiWongZeroCount.v1.bound_second)
    (hCor : SourceCorollary13) {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hb20 : 20 ≤ log b) (hb25 : log b ≤ 25) {φ φ' : ℝ → ℝ}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (uIcc a b)) (hφa : 0 ≤ φ a) (hφb : 0 < φ b) :
    IEANTN.zetaZeroesSum Set.univ (Ioc a b) (fun ρ => φ ρ.im) ≤
      weightedBudget upper lower φ φ' a b ∧
        weightedBudget upper lower φ φ' a b + φ b / 4 < weightedBudget rosser rosser φ φ' a b := by
  exact ⟨actual_weighted_zero_upper hRosser hFirst hSecond hCor ha hab hd hc hφa hφb.le,
    weighted_budget_strict_band ha hab hb20 hb25 hc hφa hφb⟩

#print axioms actual_weighted_zero_improves

end RHFrontier.PNT.BWPortfolio

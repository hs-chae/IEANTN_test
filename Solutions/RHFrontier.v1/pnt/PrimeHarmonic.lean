/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import SignedPiEnvelope
import Mathlib.NumberTheory.AbelSummation

set_option maxHeartbeats 800000

/-! Actual local prime harmonic sums and directional PNT transport. The generic
principal-value logarithmic-integral theory is used only for its derivative;
the offset is preserved exactly. No new numerical or analytic input is added. -/
namespace RHFrontier.PNT.PrimeHarmonic
open Real Finset MeasureTheory Set IEANTN

noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

noncomputable def primeHarmonic (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * primeIndicator n

theorem prime_indicator_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, primeIndicator k = (n.primeCounting : ℝ) := by
  classical
  have hr : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  simp [primeIndicator, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, hr]

/-- This is a finite sum of actual primes in the right-closed interval. -/
theorem prime_harmonic_filter (a b : ℝ) :
    primeHarmonic a b = ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
  classical
  simp [primeHarmonic, primeIndicator, Finset.sum_filter, mul_ite]

theorem actual_prime_abel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    primeHarmonic a b = primeCounting b / b - primeCounting a / a +
      ∫ t in a..b, primeCounting t / t ^ 2 := by
  have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc a b) :=
    ((continuousOn_id.pow 2).inv₀ (fun t ht =>
      pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))).neg
  have key := sum_mul_eq_sub_sub_integral_mul primeIndicator ha.le hab
    (fun t ht => (hasDerivAt_inv (ne_of_gt (ha.trans_le ht.1))).differentiableAt)
    (by simpa only [deriv_inv'] using hc.integrableOn_Icc)
  simp_rw [prime_indicator_sum] at key
  rw [← intervalIntegral.integral_of_le hab] at key
  simpa [primeHarmonic, primeCounting, div_eq_mul_inv, mul_comm] using key

/-- Integrability is obtained from the actual finite prime-counting step function. -/
theorem prime_count_div_sq_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => primeCounting t / t ^ 2) volume a b := by
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht =>
      pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have hi := integrableOn_mul_sum_Icc primeIndicator (m := 0) ha.le hc.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [prime_indicator_sum, primeCounting, div_eq_mul_inv, mul_comm] using hi

 theorem li_div_sq_continuous {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => IEANTN.li t / t ^ 2) (Set.Icc a b) := by
  have hl : ContinuousOn IEANTN.li (Set.Icc a b) := by
    intro t ht
    exact (RHContinuation.Ramanujan.actual_li_hasDerivAt (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  exact hl.div (continuousOn_id.pow 2) (fun t ht =>
    pow_ne_zero 2 (ne_of_gt (lt_trans zero_lt_one (ha.trans_le ht.1))))

/-- The antiderivative uses the actual principal-value logarithmic integral. -/
theorem li_div_sq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, IEANTN.li t / t ^ 2) =
      log (log b) - log (log a) - IEANTN.li b / b + IEANTN.li a / a := by
  have hd (t : ℝ) (ht : 1 < t) :
      HasDerivAt (fun x : ℝ => log (log x) - IEANTN.li x / x)
        (IEANTN.li t / t ^ 2) t := by
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
    have hl0 : log t ≠ 0 := (log_pos ht).ne'
    have hlog := (hasDerivAt_log ht0).log hl0
    have hquot := (RHContinuation.Ramanujan.actual_li_hasDerivAt ht).div (hasDerivAt_id t) ht0
    convert hlog.sub hquot using 1 <;>
      first | rfl | (simp only [id_eq]; field_simp [ht0, hl0]; ring)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (ha.trans_le ((Set.uIcc_of_le hab) ▸ ht).1))
    (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact (li_div_sq_continuous ha).integrableOn_Icc)
  linarith only [hF]

/-- Exact local Mertens discrepancy, with all endpoint conventions preserved. -/
theorem prime_harmonic_error_identity {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    primeHarmonic a b - (log (log b) - log (log a)) =
      (primeCounting b - IEANTN.li b) / b - (primeCounting a - IEANTN.li a) / a +
        ∫ t in a..b, (primeCounting t - IEANTN.li t) / t ^ 2 := by
  have hp := prime_count_div_sq_integrable (lt_trans zero_lt_one ha) hab
  have hl : IntervalIntegrable (fun t : ℝ => IEANTN.li t / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (li_div_sq_continuous ha).integrableOn_Icc
  have hdiff : (∫ t in a..b, (primeCounting t - IEANTN.li t) / t ^ 2) =
      (∫ t in a..b, primeCounting t / t ^ 2) - ∫ t in a..b, IEANTN.li t / t ^ 2 := by
    simp_rw [sub_div]
    exact intervalIntegral.integral_sub hp hl
  rw [hdiff, li_div_sq_integral ha hab, actual_prime_abel (lt_trans zero_lt_one ha) hab]
  ring

noncomputable def regularLower (L : ℝ) : ℝ :=
  -psiError L - RHPrimeCounting.v5.profile L - RHPrimeCounting.v6.effectiveRemainder L

noncomputable def regularUpper (L : ℝ) : ℝ :=
  psiError L + RHPrimeCounting.v5.profile L - squareLower L

noncomputable def oldError (L : ℝ) : ℝ :=
  RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound L

noncomputable def upperBudget (a b : ℝ) : ℝ :=
  regularUpper (log b) / b - regularLower (log a) / a +
    ∫ t in a..b, regularUpper (log t) / t ^ 2

noncomputable def lowerBudget (a b : ℝ) : ℝ :=
  regularLower (log b) / b - regularUpper (log a) / a +
    ∫ t in a..b, regularLower (log t) / t ^ 2

noncomputable def oldBudget (a b : ℝ) : ℝ :=
  oldError (log b) / b + oldError (log a) / a +
    ∫ t in a..b, oldError (log t) / t ^ 2

 theorem log_height {a b t : ℝ} (ha : exp 70 ≤ a) (ht : t ∈ Set.Icc a b) :
    70 ≤ log t := by
  have h := log_le_log (exp_pos (70 : ℝ)) (ha.trans ht.1)
  simpa only [log_exp] using h

/-- The numerical profiles are integrable on their actual analytic domain. -/
theorem regular_upper_continuous {a b : ℝ} (ha : exp 70 ≤ a) :
    ContinuousOn (fun t : ℝ => regularUpper (log t) / t ^ 2) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt ((exp_pos (70 : ℝ)).trans_le (ha.trans ht.1))
  have hL : 70 ≤ log t := log_height ha ht
  have hL0 : log t ≠ 0 := by linarith
  have hL2 : log t / 2 ≠ 0 := by linarith
  have hL8 : log t - 8 ≠ 0 := by linarith
  have htSq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hLSq : log t ^ 2 ≠ 0 := pow_ne_zero 2 hL0
  have hPi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  apply ContinuousAt.continuousWithinAt
  unfold regularUpper psiError RHPrimeCounting.v5.profile squareLower
    RHOcticEvolution.boxBound RHSmoothing.envelope RHSmoothing.v
  fun_prop (disch := solve | assumption | positivity | norm_num)

 theorem old_error_continuous {a b : ℝ} (ha : exp 70 ≤ a) :
    ContinuousOn (fun t : ℝ => oldError (log t) / t ^ 2) (Set.Icc a b) := by
  have hc : ContinuousOn (fun t : ℝ =>
      (psiError (log t) + RHPrimeCounting.v5.profile (log t) +
        min (RHPrimeCounting.v3.primePowerRemainder (log t))
          (RHPrimeCounting.v6.rawRemainder (log t)) + 2) / t ^ 2) (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ((exp_pos (70 : ℝ)).trans_le (ha.trans ht.1))
    have hL : 70 ≤ log t := log_height ha ht
    have hL0 : log t ≠ 0 := by linarith
    have hL2 : log t / 2 ≠ 0 := by linarith
    have hL8 : log t - 8 ≠ 0 := by linarith
    have hL28 : log t / 2 - 8 ≠ 0 := by linarith
    have htSq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have hLSq : log t ^ 2 ≠ 0 := pow_ne_zero 2 hL0
    have hL2Sq : (log t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hL2
    have h2 : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hldiv : log t / log 2 ≠ 0 := div_ne_zero hL0 h2
    have hPi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have harg : (1 : ℝ) < exp (log t / 2) := by
      have h := exp_lt_exp.mpr (show (0 : ℝ) < log t / 2 by linarith)
      simpa only [exp_zero] using h
    have hinner : ContinuousAt (fun u : ℝ => exp (log u / 2)) t := by
      fun_prop (disch := exact ht0)
    have hli : ContinuousAt (fun u : ℝ => IEANTN.li (exp (log u / 2))) t :=
      (RHContinuation.Ramanujan.actual_li_hasDerivAt harg).continuousAt.comp
        (f := fun u : ℝ => exp (log u / 2)) hinner
    have hm : ContinuousAt (fun u : ℝ => psiError (log u)) t := by
      unfold psiError RHOcticEvolution.boxBound RHSmoothing.envelope RHSmoothing.v
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hp : ContinuousAt (fun u : ℝ => RHPrimeCounting.v5.profile (log u)) t := by
      unfold RHPrimeCounting.v5.profile
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hr : ContinuousAt (fun u : ℝ => RHPrimeCounting.v3.primePowerRemainder (log u)) t := by
      unfold RHPrimeCounting.v3.primePowerRemainder
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hcp : ContinuousAt (fun u : ℝ => exp ((log u / 2) / 2) / (log u / 2) *
        RHOcticEvolution.boxBound (log u / 2)) t := by
      unfold RHOcticEvolution.boxBound RHSmoothing.envelope RHSmoothing.v
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hcf : ContinuousAt (fun u : ℝ => RHPrimeCounting.v5.profile (log u / 2)) t := by
      unfold RHPrimeCounting.v5.profile
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hq : ContinuousAt (fun u : ℝ => exp (log u / 4) / 2) t := by
      fun_prop (disch := exact ht0)
    have htail : ContinuousAt (fun u : ℝ => exp (log u / 3) * log (log u / log 2)) t := by
      fun_prop (disch := solve | assumption | positivity | norm_num)
    have hraw : ContinuousAt (fun u : ℝ => RHPrimeCounting.v6.rawRemainder (log u)) t := by
      unfold RHPrimeCounting.v6.rawRemainder RHPrimeCounting.v6.Jupper
      exact ((((hli.add hcp).add hcf).div_const 2).add hq).add htail
    have htwo : ContinuousAt (fun _ : ℝ => (2 : ℝ)) t := continuousAt_const
    exact ((((hm.add hp).add (hr.min hraw)).add htwo).div
      (continuousAt_id.pow 2) htSq).continuousWithinAt
  apply hc.congr
  intro t ht
  simp only [oldError, RHPrimeCounting.v6.piEnvelope,
    RHPrimeCounting.v6.effectiveRemainder, ite_eq_left (log_height ha ht), psiError]

 theorem regular_lower_continuous {a b : ℝ} (ha : exp 70 ≤ a) :
    ContinuousOn (fun t : ℝ => regularLower (log t) / t ^ 2) (Set.Icc a b) := by
  have hconstant : ContinuousOn (fun t : ℝ => (2 : ℝ) / t ^ 2) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht =>
      pow_ne_zero 2 (ne_of_gt ((exp_pos (70 : ℝ)).trans_le (ha.trans ht.1))))
  have heq : (fun t : ℝ => regularLower (log t) / t ^ 2) =
      fun t : ℝ => -(oldError (log t) / t ^ 2) + 2 / t ^ 2 := by
    funext t
    unfold regularLower oldError psiError RHPrimeCounting.v6.piEnvelope
    ring
  rw [heq]
  exact (old_error_continuous ha).neg.add hconstant

 theorem actual_regular_pi_bounds
    (box : RHSmoothing.v3.box_psi) (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {x : ℝ} (hx : exp 70 ≤ x) :
    regularLower (log x) ≤ primeCounting x - IEANTN.li x ∧
      primeCounting x - IEANTN.li x ≤ regularUpper (log x) := by
  have hx0 : 0 < x := (exp_pos (70 : ℝ)).trans_le hx
  have hx1 : 1 < x := by
    have h := exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 70)
    have he : (1 : ℝ) < exp 70 := by simpa only [exp_zero] using h
    exact he.trans_le hx
  have hL : 70 ≤ log x := by
    have h := log_le_log (exp_pos (70 : ℝ)) hx
    simpa only [log_exp] using h
  have bounds := actual_pi_signed box comp feedback hL
  rw [exp_log hx0] at bounds
  have offset := RHContinuation.Ramanujan.actual_li_Li_offset hx1
  dsimp only [regularLower, regularUpper]
  dsimp only [piSignedLower, piSignedUpper] at bounds
  constructor <;> linarith only [bounds.1, bounds.2, offset]

/-- A new actual finite-prime consumer, rather than an allowance comparison alone. -/
theorem actual_prime_harmonic
    (box : RHSmoothing.v3.box_psi) (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    lowerBudget a b ≤ primeHarmonic a b - (log (log b) - log (log a)) ∧
      primeHarmonic a b - (log (log b) - log (log a)) ≤ upperBudget a b := by
  have ha0 : 0 < a := (exp_pos (70 : ℝ)).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have ha1 : 1 < a := by
    have h := exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 70)
    have he : (1 : ℝ) < exp 70 := by simpa only [exp_zero] using h
    exact he.trans_le ha
  have hp := prime_count_div_sq_integrable ha0 hab
  have hli : IntervalIntegrable (fun t : ℝ => IEANTN.li t / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (li_div_sq_continuous ha1).integrableOn_Icc
  have he : IntervalIntegrable (fun t : ℝ => (primeCounting t - IEANTN.li t) / t ^ 2) volume a b := by
    simpa only [sub_div] using hp.sub hli
  have hu : IntervalIntegrable (fun t : ℝ => regularUpper (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (regular_upper_continuous ha).integrableOn_Icc
  have hl : IntervalIntegrable (fun t : ℝ => regularLower (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (regular_lower_continuous ha).integrableOn_Icc
  have point (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    actual_regular_pi_bounds box comp feedback (ha.trans ht.1)
  have il := intervalIntegral.integral_mono_on hab hl he
    (fun t ht => div_le_div_of_nonneg_right (point t ht).1 (sq_nonneg t))
  have iu := intervalIntegral.integral_mono_on hab he hu
    (fun t ht => div_le_div_of_nonneg_right (point t ht).2 (sq_nonneg t))
  have ba := actual_regular_pi_bounds box comp feedback ha
  have bb := actual_regular_pi_bounds box comp feedback (ha.trans hab)
  have al := div_le_div_of_nonneg_right ba.1 ha0.le
  have au := div_le_div_of_nonneg_right ba.2 ha0.le
  have bl := div_le_div_of_nonneg_right bb.1 hb0.le
  have bu := div_le_div_of_nonneg_right bb.2 hb0.le
  rw [prime_harmonic_error_identity ha1 hab]
  unfold lowerBudget upperBudget
  constructor <;> linarith only [il, iu, al, au, bl, bu]

 theorem reciprocal_sq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (2 : ℝ) / t ^ 2) = 2 / a - 2 / b := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => -(2 / x)) (2 / t ^ 2) t := by
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := ne_of_gt (ha.trans_le ht.1)
    convert (hasDerivAt_inv ht0).const_mul (-2 : ℝ) using 1 <;>
      first | rfl | (funext x; simp only [div_eq_mul_inv, neg_mul]) |
        (simp only [div_eq_mul_inv, neg_mul]; ring)
  have hc : ContinuousOn (fun t : ℝ => (2 : ℝ) / t ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (ha.trans_le ht.1)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  linarith only [h]

 theorem regular_lower_old_identity (L : ℝ) : regularLower L + oldError L = 2 := by
  unfold regularLower oldError psiError RHPrimeCounting.v6.piEnvelope
  ring

 theorem regular_upper_old_identity (L : ℝ) :
    oldError L - regularUpper L =
      RHPrimeCounting.v6.effectiveRemainder L + squareLower L + 2 := by
  unfold regularUpper oldError psiError RHPrimeCounting.v6.piEnvelope
  ring

 theorem regular_upper_gain (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {L : ℝ} (hL : 70 ≤ L) :
    2 + 2 * squareLower L ≤ oldError L - regularUpper L := by
  rw [regular_upper_old_identity]
  have lower := actual_prime_power_lower box hL
  have upper := feedback L (by linarith only [hL] : 35 ≤ L)
  linarith only [lower, upper]

/-- Strict improvement of the complete old upper allowance, including its integral. -/
theorem upper_budget_gain (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    upperBudget a b + 4 / a + 2 * squareLower (log b) / b ≤ oldBudget a b := by
  have ha0 : 0 < a := (exp_pos (70 : ℝ)).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hu : IntervalIntegrable (fun t : ℝ => regularUpper (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (regular_upper_continuous ha).integrableOn_Icc
  have ho : IntervalIntegrable (fun t : ℝ => oldError (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (old_error_continuous ha).integrableOn_Icc
  have htwo : IntervalIntegrable (fun t : ℝ => (2 : ℝ) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (ha0.trans_le ht.1)))).integrableOn_Icc
  have point (t : ℝ) (ht : t ∈ Set.Icc a b) :
      regularUpper (log t) / t ^ 2 + 2 / t ^ 2 ≤ oldError (log t) / t ^ 2 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    have hL := log_height ha ht
    have gain := regular_upper_gain box feedback hL
    have pos := squareLower_pos hL
    linarith only [gain, pos]
  have hmon := intervalIntegral.integral_mono_on hab (hu.add htwo) ho point
  rw [intervalIntegral.integral_add hu htwo, reciprocal_sq_integral ha0 hab] at hmon
  have hbL := log_height ha (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
  have hB := div_le_div_of_nonneg_right (regular_upper_gain box feedback hbL) hb0.le
  have hA : oldError (log a) / a + regularLower (log a) / a = 2 / a := by
    calc
      oldError (log a) / a + regularLower (log a) / a =
          (regularLower (log a) + oldError (log a)) / a := by ring
      _ = 2 / a := by rw [regular_lower_old_identity]
  unfold upperBudget oldBudget
  simp only [div_eq_mul_inv] at hmon hB hA ⊢
  nlinarith only [hmon, hB, hA]

/-- The left allowance also gains from the same exact constant cancellation. -/
theorem lower_budget_gain (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    (4 + 2 * squareLower (log a)) / a - oldBudget a b ≤ lowerBudget a b := by
  have ha0 : 0 < a := (exp_pos (70 : ℝ)).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hl : IntervalIntegrable (fun t : ℝ => regularLower (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (regular_lower_continuous ha).integrableOn_Icc
  have ho : IntervalIntegrable (fun t : ℝ => oldError (log t) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (old_error_continuous ha).integrableOn_Icc
  have hi : (∫ t in a..b, regularLower (log t) / t ^ 2) +
      (∫ t in a..b, oldError (log t) / t ^ 2) = 2 / a - 2 / b := by
    rw [← intervalIntegral.integral_add hl ho]
    have hf : (fun t : ℝ => regularLower (log t) / t ^ 2 + oldError (log t) / t ^ 2) =
        (fun t : ℝ => 2 / t ^ 2) := by
      funext t
      rw [← add_div, regular_lower_old_identity]
    rw [hf, reciprocal_sq_integral ha0 hab]
  have haL := log_height ha (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
  have hA := div_le_div_of_nonneg_right (regular_upper_gain box feedback haL) ha0.le
  have hB : regularLower (log b) / b + oldError (log b) / b = 2 / b := by
    rw [← add_div, regular_lower_old_identity]
  unfold lowerBudget oldBudget
  simp only [div_eq_mul_inv] at hi hA hB ⊢
  nlinarith only [hi, hA, hB]

noncomputable def improvedBudget (a b : ℝ) : ℝ := max (upperBudget a b) (-lowerBudget a b)

theorem actual_prime_harmonic_absolute
    (box : RHSmoothing.v3.box_psi) (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    |primeHarmonic a b - (log (log b) - log (log a))| ≤ improvedBudget a b := by
  have bounds := actual_prime_harmonic box comp feedback ha hab
  have hU := le_max_left (upperBudget a b) (-lowerBudget a b)
  have hL := le_max_right (upperBudget a b) (-lowerBudget a b)
  apply abs_le.mpr
  unfold improvedBudget
  constructor <;> linarith only [bounds.1, bounds.2, hU, hL]

/-- Both directional gains remain strictly positive after Abel transport. -/
theorem improved_budget_strict (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    improvedBudget a b < oldBudget a b := by
  have ha0 : 0 < a := (exp_pos (70 : ℝ)).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have haL := log_height ha (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
  have hbL := log_height ha (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
  have sa := squareLower_pos haL
  have sb := squareLower_pos hbL
  have four : 0 < (4 : ℝ) / a := div_pos (by norm_num) ha0
  have posA : 0 < (4 + 2 * squareLower (log a)) / a := div_pos (by linarith) ha0
  have posB : 0 ≤ 2 * squareLower (log b) / b := div_nonneg (by positivity) hb0.le
  have upper := upper_budget_gain box feedback ha hab
  have lower := lower_budget_gain box feedback ha hab
  exact max_lt_iff.mpr ⟨by linarith only [upper, four, posB], by linarith only [lower, posA]⟩

theorem actual_prime_harmonic_strict_old
    (box : RHSmoothing.v3.box_psi) (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {a b : ℝ} (ha : exp 70 ≤ a) (hab : a ≤ b) :
    |primeHarmonic a b - (log (log b) - log (log a))| < oldBudget a b :=
  (actual_prime_harmonic_absolute box comp feedback ha hab).trans_lt
    (improved_budget_strict box feedback ha hab)

#print axioms prime_harmonic_filter
#print axioms actual_prime_abel
#print axioms prime_harmonic_error_identity
#print axioms actual_prime_harmonic
#print axioms actual_prime_harmonic_absolute
#print axioms upper_budget_gain
#print axioms lower_budget_gain
#print axioms improved_budget_strict
#print axioms actual_prime_harmonic_strict_old
end RHFrontier.PNT.PrimeHarmonic

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.RHPrimeCounting.v6.Conclusions
import IEANTN.Nodes.RHSmoothing.v3.Conclusions
import LiPVDefinition
import LeeNosalPortfolio

/-! Signed prime-square recovery for actual ordinary prime counting. Generic
principal-value li theory is reused solely to preserve the exact Li-from-two
offset. No Ramanujan inequality is imported or used. -/
namespace RHFrontier.PNT
open Real Finset IEANTN

 theorem prime_root_zero_past_log {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : ⌊log x / log 2⌋₊ ≤ k) : primeCounting (x ^ (1 / (k + 1 : ℝ))) = 0 := by
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hf := Nat.lt_floor_add_one (log x / log 2)
  have hkcast : (⌊log x / log 2⌋₊ : ℝ) ≤ k := by exact_mod_cast hk
  have hh : log x / log 2 < (k : ℝ) + 1 := by linarith only [hf, hkcast]
  have hm : log x < ((k : ℝ) + 1) * log 2 := (div_lt_iff₀ h2).mp hh
  have hroot : x ^ (1 / (k + 1 : ℝ)) < 2 := by
    rw [rpow_def_of_pos hx]
    calc
      exp (log x * (1 / (k + 1 : ℝ))) < exp (log 2) := by
        apply exp_lt_exp.mpr
        simpa [div_eq_mul_inv] using
          (div_lt_iff₀ hk1).mpr (by simpa [mul_comm] using hm)
      _ = 2 := exp_log (by norm_num)
  have small : ⌊x ^ (1 / (k + 1 : ℝ))⌋₊ < 2 :=
    (Nat.floor_lt (rpow_nonneg hx.le _)).mpr hroot
  have countZero := Nat.primeCounting_eq_zero_iff.mpr (by omega :
    ⌊x ^ (1 / (k + 1 : ℝ))⌋₊ ≤ 1)
  simpa only [primeCounting, countZero, Nat.cast_zero]

#print axioms prime_root_zero_past_log

theorem riemann_series_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => primeCounting (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)) := by
  apply summable_of_ne_finset_zero (s := range ⌊log x / log 2⌋₊)
  intro k hk
  have past : ⌊log x / log 2⌋₊ ≤ k := by simpa only [mem_range, not_lt] using hk
  rw [prime_root_zero_past_log hx past, zero_div]

#print axioms riemann_series_summable

theorem prime_square_lower {x : ℝ} (hx : 0 < x) :
    primeCounting (sqrt x) / 2 ≤ riemannPrimeCounting x - primeCounting x := by
  have finiteLower := (riemann_series_summable hx).sum_le_tsum ({0, 1} : Finset ℕ)
    (fun k _ => by unfold primeCounting; positivity)
  norm_num at finiteLower
  rw [← sqrt_eq_rpow] at finiteLower
  have lower : primeCounting x + primeCounting (sqrt x) / 2 ≤ riemannPrimeCounting x := by
    simpa only [riemannPrimeCounting, one_div] using finiteLower
  linarith only [lower]

#print axioms prime_square_lower

theorem psi_le_pi_log {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x ≤ primeCounting x * log x := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hf2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfpos : 0 < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have logarithm := log_le_log hfpos (Nat.floor_le hx0)
  have finite := Chebyshev.psi_le_primeCounting_mul_log ⌊x⌋₊
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  exact finite.trans (mul_le_mul_of_nonneg_left logarithm (by positivity))

#print axioms psi_le_pi_log

noncomputable def squareLower (L : ℝ) : ℝ :=
  (exp (L / 2) - sqrt (exp (L / 2)) * RHOcticEvolution.boxBound (L / 2)) / L

theorem actual_prime_power_lower (box : RHSmoothing.v3.box_psi)
    {L : ℝ} (hL : 70 ≤ L) :
    squareLower L ≤ riemannPrimeCounting (exp L) - primeCounting (exp L) := by
  have Lpos : 0 < L := by linarith only [hL]
  have half35 : 35 ≤ L / 2 := by linarith only [hL]
  have y2 : (2 : ℝ) ≤ exp (L / 2) := by linarith [add_one_le_exp (L / 2)]
  have boxed := box (exp (L / 2)) (exp_le_exp.mpr half35)
  rw [log_exp] at boxed
  have psiLower := (abs_le.mp boxed).1
  have psiPi := psi_le_pi_log y2
  rw [log_exp] at psiPi
  have square := prime_square_lower (exp_pos L)
  have root : sqrt (exp L) = exp (L / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos L), log_exp]
    congr 1
    ring
  rw [root] at square
  apply le_trans _ square
  unfold squareLower
  apply (div_le_iff₀ Lpos).mpr
  nlinarith only [psiLower, psiPi]

#print axioms actual_prime_power_lower

noncomputable def psiError (L : ℝ) : ℝ :=
  exp (L / 2) / L * RHOcticEvolution.boxBound L

noncomputable def piSignedLower (L : ℝ) : ℝ :=
  -psiError L - RHPrimeCounting.v5.profile L - RHPrimeCounting.v6.effectiveRemainder L + IEANTN.li 2

noncomputable def piSignedUpper (L : ℝ) : ℝ :=
  psiError L + RHPrimeCounting.v5.profile L - squareLower L + IEANTN.li 2

/-- Both signs retain their distinct prime-power corrections and the exact li2 offset. -/
theorem actual_pi_signed (box : RHSmoothing.v3.box_psi)
    (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {L : ℝ} (hL : 70 ≤ L) :
    piSignedLower L ≤ primeCounting (exp L) - IEANTN.Li (exp L) ∧
      primeCounting (exp L) - IEANTN.Li (exp L) ≤ piSignedUpper L := by
  have Lpos : 0 < L := by linarith only [hL]
  have h35 : 35 ≤ L := by linarith only [hL]
  have h24 : 24 ≤ L := by linarith only [hL]
  have root : sqrt (exp L) = exp (L / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos L), log_exp]
    congr 1
    ring
  have boxed := box (exp L) (exp_le_exp.mpr h35)
  rw [log_exp, root] at boxed
  have psiBounds := abs_le.mp boxed
  have termLower : -psiError L ≤ (Chebyshev.psi (exp L) - exp L) / L := by
    dsimp [psiError]
    have divided := div_le_div_of_nonneg_right psiBounds.1 Lpos.le
    calc
      -(exp (L / 2) / L * RHOcticEvolution.boxBound L) =
          -(exp (L / 2) * RHOcticEvolution.boxBound L) / L := by ring
      _ ≤ _ := divided
  have termUpper : (Chebyshev.psi (exp L) - exp L) / L ≤ psiError L := by
    dsimp [psiError]
    have divided := div_le_div_of_nonneg_right psiBounds.2 Lpos.le
    calc
      _ ≤ exp (L / 2) * RHOcticEvolution.boxBound L / L := divided
      _ = exp (L / 2) / L * RHOcticEvolution.boxBound L := by ring
  have compensated := comp (exp L) (exp_le_exp.mpr h24)
  rw [log_exp] at compensated
  have compBounds := abs_le.mp compensated
  simp only [RHPrimeCounting.v3.error, log_exp] at compBounds
  have qLower := actual_prime_power_lower box hL
  have qUpper := feedback L h35
  have x1 : 1 < exp L := by linarith [add_one_le_exp L]
  have offset := RHContinuation.Ramanujan.actual_li_Li_offset x1
  dsimp [piSignedLower, piSignedUpper]
  constructor <;> linarith only [termLower, termUpper, compBounds.1, compBounds.2,
    qLower, qUpper, offset]

#print axioms actual_pi_signed

noncomputable def piSignedInterval (A B : ℝ) : ℝ :=
  IEANTN.Li (exp B) - IEANTN.Li (exp A) + piSignedLower B - piSignedUpper A

/-- Correlated two-endpoint count. The same li2 offset cancels exactly. -/
theorem actual_pi_signed_interval (box : RHSmoothing.v3.box_psi)
    (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback)
    {A B : ℝ} (hA : 70 ≤ A) (hAB : A ≤ B) :
    piSignedInterval A B ≤ primeCounting (exp B) - primeCounting (exp A) := by
  have atA := actual_pi_signed box comp feedback hA
  have atB := actual_pi_signed box comp feedback (hA.trans hAB)
  unfold piSignedInterval
  linarith only [atA.2, atB.1]

/-- Exact whole-function gain over the old v6 symmetric interval expression. -/
theorem signed_interval_gain (A B : ℝ) :
    piSignedInterval A B - (IEANTN.Li (exp B) - IEANTN.Li (exp A) -
      RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound A -
        RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound B) =
      RHPrimeCounting.v6.effectiveRemainder A + squareLower A + 4 := by
  unfold piSignedInterval piSignedLower piSignedUpper psiError RHPrimeCounting.v6.piEnvelope
  ring

#print axioms actual_pi_signed_interval
#print axioms signed_interval_gain

theorem squareLower_pos {L : ℝ} (hL : 70 ≤ L) : 0 < squareLower L := by
  have Lpos : 0 < L := by linarith only [hL]
  have z35 : 35 ≤ L / 2 := by linarith only [hL]
  have z0 : 0 ≤ L / 2 := by linarith only [hL]
  have log0 : 0 ≤ log (L / 2) := log_nonneg (by linarith only [hL])
  have comparison := box_strictly_below_lee_nosal_two z35
  have lnUpper : leeNosalTwo (L / 2) ≤ (L / 2) ^ 2 / 8 := by
    apply le_trans (b := (L / 2) ^ 2 / (8 * π))
    · unfold leeNosalTwo
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 8 * π)).mpr
      nlinarith only [mul_nonneg z0 log0]
    · exact div_le_div_of_nonneg_left (sq_nonneg (L / 2)) (by norm_num)
        (by nlinarith [pi_gt_d2] : (8 : ℝ) ≤ 8 * π)
  have taylor := sum_le_exp_of_nonneg (show 0 ≤ L / 2 / 2 by positivity) 3
  norm_num [Finset.sum_range_succ] at taylor
  have eLower : (L / 2) ^ 2 / 8 < exp (L / 2 / 2) := by nlinarith only [taylor, hL]
  have root : sqrt (exp (L / 2)) = exp (L / 2 / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos (L / 2)), log_exp]
    congr 1
    ring
  have bRoot : RHOcticEvolution.boxBound (L / 2) < sqrt (exp (L / 2)) := by
    rw [root]
    linarith only [comparison, lnUpper, eLower]
  unfold squareLower
  apply div_pos _ Lpos
  have rootPositive : 0 < sqrt (exp (L / 2)) := sqrt_pos.mpr (exp_pos (L / 2))
  have product := mul_pos rootPositive (sub_pos.mpr bRoot)
  nlinarith only [product, sq_sqrt (exp_nonneg (L / 2))]

#print axioms squareLower_pos

/-- A growing, explicit interval gain rather than an unexplained rounding gain. -/
theorem signed_interval_gain_lower (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {A B : ℝ} (hA : 70 ≤ A) :
    4 + 2 * squareLower A ≤
      piSignedInterval A B - (IEANTN.Li (exp B) - IEANTN.Li (exp A) -
        RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound A -
          RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound B) := by
  rw [signed_interval_gain]
  have lower := actual_prime_power_lower box hA
  have upper := feedback A (by linarith only [hA] : 35 ≤ A)
  linarith only [lower, upper]

theorem signed_interval_strict_gain (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {A B : ℝ} (hA : 70 ≤ A) :
    4 < piSignedInterval A B - (IEANTN.Li (exp B) - IEANTN.Li (exp A) -
      RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound A -
        RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound B) := by
  have gain := signed_interval_gain_lower box feedback (B := B) hA
  have positive := squareLower_pos hA
  linarith only [gain, positive]

#print axioms signed_interval_gain_lower
#print axioms signed_interval_strict_gain

theorem li_two_le_two : IEANTN.li 2 ≤ 2 := by
  have regular := RHContinuation.Ramanujan.li_pv_regularization (by norm_num : (1 : ℝ) < 2)
  norm_num [RHContinuation.Ramanujan.liRegularPrimitive] at regular
  have upper (t : ℝ) : RHContinuation.Ramanujan.liRegularPositive t ≤ 1 := by
    have norm := RHContinuation.Ramanujan.liRegularPositive_norm t
    rw [Real.norm_eq_abs] at norm
    exact (le_abs_self _).trans norm
  have integral := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    (RHContinuation.Ramanujan.liRegularPositive_integrable 0 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 2)
    (fun t _ => upper t)
  rw [regular]
  simpa using integral

#print axioms li_two_le_two

theorem signed_upper_gain (L : ℝ) :
    RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound L - piSignedUpper L =
      RHPrimeCounting.v6.effectiveRemainder L + squareLower L + 2 - IEANTN.li 2 := by
  unfold RHPrimeCounting.v6.piEnvelope piSignedUpper psiError
  ring

theorem signed_upper_gain_lower (box : RHSmoothing.v3.box_psi)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {L : ℝ} (hL : 70 ≤ L) :
    2 * squareLower L ≤
      RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound L - piSignedUpper L := by
  rw [signed_upper_gain]
  have lower := actual_prime_power_lower box hL
  have upper := feedback L (by linarith only [hL] : 35 ≤ L)
  linarith only [lower, upper, li_two_le_two]

/-- Actual directional improvement, with unchanged analytic providers. -/
theorem actual_pi_upper_improves (box : RHSmoothing.v3.box_psi)
    (comp : RHPrimeCounting.v5.compensation_profile)
    (feedback : RHPrimeCounting.v6.prime_power_feedback) {L : ℝ} (hL : 70 ≤ L) :
    primeCounting (exp L) - IEANTN.Li (exp L) ≤ piSignedUpper L ∧
      piSignedUpper L < RHPrimeCounting.v6.piEnvelope RHOcticEvolution.boxBound L := by
  refine ⟨(actual_pi_signed box comp feedback hL).2, ?_⟩
  have gain := signed_upper_gain_lower box feedback hL
  have positive := squareLower_pos hL
  linarith only [gain, positive]

#print axioms signed_upper_gain
#print axioms signed_upper_gain_lower
#print axioms actual_pi_upper_improves

end RHFrontier.PNT

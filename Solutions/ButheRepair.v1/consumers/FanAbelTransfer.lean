/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteCheckerSoundness
import ButhePrimeLeft
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual inclusive weighted-prime partial summation behind Fan–Pomerance (20)–(23). -/
namespace ButheRepair.FanPomerance.Abel
open Real Finset MeasureTheory
open ButheRepair.FanPomerance.Finite
noncomputable def weight (t : ℝ) : ℝ := (t * Real.log t ^ 2)⁻¹
noncomputable def weightDeriv (t : ℝ) : ℝ :=
  -(Real.log t ^ 2 + 2 * Real.log t) / (t * Real.log t ^ 2) ^ 2
noncomputable def primeLog (n : Nat) : ℝ := if n.Prime then Real.log n else 0

theorem weight_hasDerivAt {t : ℝ} (ht : 1 < t) :
    HasDerivAt weight (weightDeriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hd := ((hasDerivAt_id t).mul ((Real.hasDerivAt_log ht0).pow 2)).inv
    (mul_ne_zero ht0 (pow_ne_zero _ hl))
  convert hd using 1 <;> try rfl
  dsimp [weightDeriv]
  field_simp [ht0, hl]
  <;> ring

theorem weightDeriv_nonpos {t : ℝ} (ht : 1 < t) : weightDeriv t ≤ 0 := by
  have hl := (Real.log_pos ht).le
  unfold weightDeriv
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg (Real.log t)]
  · positivity

theorem primitive_hasDerivAt {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => x * weight x + (Real.log x)⁻¹) (t * weightDeriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hd := ((hasDerivAt_id t).mul (weight_hasDerivAt ht)).add
    ((Real.hasDerivAt_log ht0).inv hl)
  convert hd using 1 <;> try rfl
  dsimp [weight]
  field_simp [ht0, hl]
  <;> ring

theorem weightDeriv_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn weightDeriv (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hd : (t * Real.log t ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ht0 (pow_ne_zero _ hl))
  unfold weightDeriv
  apply ContinuousAt.continuousWithinAt
  fun_prop

theorem theta_as_primeLog (t : ℝ) :
    Chebyshev.theta t = ∑ k ∈ Icc 0 ⌊t⌋₊, primeLog k := by
  simp [Chebyshev.theta_eq_sum_Icc, primeLog, Finset.sum_filter]

theorem inclusive_weighted_sum {q r : Nat} (hq : q.Prime) (hqr : q ≤ r) :
    (∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1 / ((p : ℝ) * Real.log p)) =
      weight r * Chebyshev.theta r - weight q * IEANTN.primeThetaLeft q -
        ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hdiff : ∀ t ∈ Set.Icc (q : ℝ) r, DifferentiableAt ℝ weight t :=
    fun t ht => (weight_hasDerivAt (hq1.trans_le ht.1)).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc (q : ℝ) r, deriv weight t = weightDeriv t :=
    fun t ht => (weight_hasDerivAt (hq1.trans_le ht.1)).deriv
  have hint : IntegrableOn (deriv weight) (Set.Icc (q : ℝ) r) := by
    apply IntegrableOn.congr_fun (weightDeriv_continuousOn hq1).integrableOn_Icc
      (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul' primeLog hqr hdiff hint
  have hsets : (Nat.primesLE r).filter (q ≤ ·) = (Icc q r).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
    tauto
  have hs : (∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1 / ((p : ℝ) * Real.log p)) =
      ∑ p ∈ Icc q r, weight p * primeLog p := by
    rw [hsets, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast h.one_lt)).ne'
      simp only [h, if_pos, primeLog, weight]
      field_simp
    · simp [h, primeLog]
  rw [hs, ← Finset.add_sum_Ioc_eq_sum_Icc hqr, hab]
  simp_rw [← theta_as_primeLog]
  have hthetaNat (n : Nat) : (∑ k ∈ Icc 0 n, primeLog k) = Chebyshev.theta (n : ℝ) := by
    simpa only [Nat.floor_natCast] using (theta_as_primeLog (n : ℝ)).symm
  rw [hthetaNat r, hthetaNat q]
  have hleft : IEANTN.primeThetaLeft q = Chebyshev.theta (q : ℝ) - Real.log q :=
    ButheRepair.Analytic.prime_theta_left_eq_sub hq
  rw [hleft]
  have hi : (∫ t in Set.Ioc (q : ℝ) r,
      deriv weight t * Chebyshev.theta t) =
      ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hqr)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv weight t * Chebyshev.theta t = weightDeriv t * Chebyshev.theta t
    rw [hderiv t ⟨ht.1.le,ht.2⟩]
  rw [hi]
  unfold primeLog
  simp only [hq, if_true]
  ring

theorem integral_t_weightDeriv {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, weightDeriv t * t) =
      b * weight b + (Real.log b)⁻¹ - (a * weight a + (Real.log a)⁻¹) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simpa only [mul_comm] using primitive_hasDerivAt (ha.trans_le ht.1)
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact (weightDeriv_continuousOn ha).mul continuousOn_id

/-- Actual source epsilon, with only the explicit theta upper hypothesis remaining. -/
theorem epsilon_from_theta_upper {q r : Nat} (hq : q.Prime) (hqr : q ≤ r)
    (htheta : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ t) :
    epsilonAt q r ≤ ((q : ℝ) - IEANTN.primeThetaLeft q) /
      ((q : ℝ) * Real.log q ^ 2) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hab : (q : ℝ) ≤ r := by exact_mod_cast hqr
  have hc := weightDeriv_continuousOn (b := (r : ℝ)) hq1
  have hIt : IntervalIntegrable (fun t => weightDeriv t * t) volume (q : ℝ) r :=
    (hc.mul continuousOn_id).intervalIntegrable_of_Icc hab
  have hItheta : IntervalIntegrable (fun t => weightDeriv t * Chebyshev.theta t)
      volume (q : ℝ) r := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    have hs := integrableOn_mul_sum_Icc primeLog (m := 0) (Nat.cast_nonneg q) hc.integrableOn_Icc
    simpa only [theta_as_primeLog] using hs
  have hint : (∫ t in (q : ℝ)..r, weightDeriv t * t) ≤
      ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t := by
    apply intervalIntegral.integral_mono_on hab hIt hItheta
    intro t ht
    exact mul_le_mul_of_nonpos_left (htheta t ht) (weightDeriv_nonpos (hq1.trans_le ht.1))
  have hrtheta := htheta (r : ℝ) ⟨hab,le_rfl⟩
  have hwr : 0 ≤ weight (r : ℝ) := by unfold weight; positivity
  have hend := mul_le_mul_of_nonneg_left hrtheta hwr
  have heq := integral_t_weightDeriv hq1 hab
  unfold epsilonAt
  rw [inclusive_weighted_sum hq hqr]
  calc
    -1 / Real.log (q : ℝ) + 1 / Real.log (r : ℝ) +
        (weight r * Chebyshev.theta r - weight q * IEANTN.primeThetaLeft q -
          ∫ t in (q : ℝ)..r, weightDeriv t * Chebyshev.theta t)
        ≤ -1 / Real.log (q : ℝ) + 1 / Real.log (r : ℝ) +
        (weight r * r - weight q * IEANTN.primeThetaLeft q -
          ∫ t in (q : ℝ)..r, weightDeriv t * t) := by linarith
    _ = ((q : ℝ) - IEANTN.primeThetaLeft q) / ((q : ℝ) * Real.log q ^ 2) := by
      rw [heq]
      unfold weight
      ring


/-- Equation (23), now consuming the actual weighted-prime sum rather than an assumed Abel inequality. -/
theorem high_equation23 {q r : Nat} (hq : q.Prime) (hr : r.Prime)
    (hqlo : 1000 ≤ q) (hqr : q ≤ r)
    (htheta : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ t)
    (hleft : (q : ℝ) - IEANTN.primeThetaLeft q ≤ (21 / 10) * Real.sqrt q) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  exact equation_23_from_left_deficit hqlo hleft
    (epsilon_from_theta_upper hq hqr htheta) (epsilon_factor_nonneg hq hr)

end ButheRepair.FanPomerance.Abel

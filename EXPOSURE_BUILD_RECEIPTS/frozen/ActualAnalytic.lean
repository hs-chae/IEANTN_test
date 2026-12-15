/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LiPVDefinition
import Mathlib.Analysis.Complex.ExponentialBounds
namespace RHContinuation.PrimeEstimates
open Real Set
set_option maxHeartbeats 1800000

private theorem at_four : IEANTN.li (exp 4) ≤ 200 := by
  have he : 1 < exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h4 : exp 4 ≤ 81 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_three.le 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  rw [li_pv_regularization he]
  have upper (t : ℝ) : liRegularPositive t ≤ 1 := by
    have norm := liRegularPositive_norm t
    rw [Real.norm_eq_abs] at norm
    exact (le_abs_self _).trans norm
  have integral := intervalIntegral.integral_mono_on (exp_pos 4).le
    (liRegularPositive_integrable 0 (exp 4))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (exp 4))
    (fun t _ => upper t)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at integral
  unfold liRegularPrimitive
  linarith [log_le_sub_one_of_pos (by linarith : 0 < exp 4 - 1)]

private noncomputable def excess (t : ℝ) : ℝ := exp t / t + 2 * exp t / t^2 - IEANTN.li (exp t)

private theorem d_excess {t : ℝ} (ht : 4 ≤ t) :
    HasDerivAt excess (exp t * (t-4)/t^3) t := by
  have tp : 0 < t := by linarith
  have h := (actual_li_hasDerivAt (Real.one_lt_exp_iff.mpr tp)).comp t (hasDerivAt_exp t)
  have hyd : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hd := (((hasDerivAt_exp t).div hyd tp.ne').add
    (((hasDerivAt_exp t).const_mul 2).div (hyd.pow 2) (show t ^ 2 ≠ 0 by positivity))).sub h
  unfold excess
  convert! hd using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [log_exp]
  field_simp
  ring

private theorem growth {t : ℝ} (ht : 42 ≤ t) : 84000*t ≤ exp t := by
  have big : (4000000 : ℝ) ≤ exp 42 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) by norm_num)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) 42
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have h := mul_le_mul big (Real.add_one_le_exp (t-42)) (by linarith) (exp_pos _).le
  rw [← exp_add, show (42:ℝ)+(t-42) = t by ring] at h
  linarith

/-- Bound for the principal-value logarithmic integral, valid on the closed ray. -/
theorem actual_w_tail_no_series {z : ℝ} (hz : 42 ≤ z) :
    z * (exp (-z) * IEANTN.li (exp z)) ≤ 21/20 := by
  have hm : MonotoneOn excess (Ici 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun _ ht => (d_excess ht).continuousAt.continuousWithinAt
    · exact fun _ ht => (d_excess (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : 4 ≤ t := interior_subset ht
      rw [(d_excess h).deriv]
      have ht0 : 0 < t := by linarith
      exact div_nonneg (mul_nonneg (exp_pos _).le (by linarith)) (by positivity)
  have hz4 : 4 ≤ z := by linarith
  have pos : 0 < z := by linarith
  have h := hm (mem_Ici.mpr (le_refl (4:ℝ))) (mem_Ici.mpr hz4) hz4
  unfold excess at h
  have low : 0 ≤ exp 4 / 4 + 2 * exp 4 / 4^2 := by positivity
  have hu : IEANTN.li (exp z) ≤ exp z / z + 2 * exp z / z^2 + 200 := by
    linarith only [at_four,h,low]
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) pos.le).trans ?_
  have hg := growth hz
  have a : 2/z ≤ (1:ℝ)/21 := (div_le_iff₀ pos).mpr (by linarith)
  have b : 200*z/exp z ≤ (1:ℝ)/420 := (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  calc
    _ = 1 + 2/z + 200*z/exp z := by field_simp
    _ ≤ 21/20 := by linarith
#print axioms actual_w_tail_no_series
end RHContinuation.PrimeEstimates

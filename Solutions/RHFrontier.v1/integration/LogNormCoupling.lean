/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapTaylorSignedLog
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.NormCoupling
open RHFrontier.SignedLog RH080Next.Explicit RHFrontier.Moments

/-- Exact dilation of a signed logarithmic moment. The origin is a null set;
no false pointwise logarithm identity at zero is used. -/
theorem signed_log_dilation_two (F : ℝ → ℝ) (hF : Integrable F)
    (hSigned : Integrable (fun u : ℝ => |F u| * log |u|)) :
    (∫ u : ℝ, |F (2 * u)| * log |u|) =
      (1 / 2 : ℝ) * (∫ u : ℝ, |F u| * log |u|) -
        (log 2 / 2) * (∫ u : ℝ, |F u|) := by
  have hAbs : Integrable (fun u : ℝ => |F u|) := by
    simpa only [Real.norm_eq_abs] using hF.norm
  have hSigned2 := hSigned.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
  have hAbs2 := hAbs.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
  have heq : (fun u : ℝ => |F (2 * u)| * log |u|) =ᵐ[volume]
      (fun u : ℝ => |F (2 * u)| * log |2 * u| - log 2 * |F (2 * u)|) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
    have hlog : log |2 * u| = log 2 + log |u| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (abs_ne_zero.mpr hu)]
    rw [hlog]
    ring
  calc
    (∫ u : ℝ, |F (2 * u)| * log |u|) =
        ∫ u : ℝ, |F (2 * u)| * log |2 * u| - log 2 * |F (2 * u)| :=
      integral_congr_ae heq
    _ = (∫ u : ℝ, |F (2 * u)| * log |2 * u|) -
        log 2 * (∫ u : ℝ, |F (2 * u)|) := by
      rw [integral_sub hSigned2 (hAbs2.const_mul (log 2)), integral_const_mul]
    _ = (1 / 2 : ℝ) * (∫ u : ℝ, |F u| * log |u|) -
        (log 2 / 2) * (∫ u : ℝ, |F u|) := by
      rw [Measure.integral_comp_mul_left (fun u : ℝ => |F u| * log |u|) 2,
        Measure.integral_comp_mul_left (fun u : ℝ => |F u|) 2]
      norm_num [smul_eq_mul] <;> ring

/-- Couple the total norm with the old signed-log lower-polynomial method
by applying the existing theorem to the dilated function. -/
theorem signed_log_coupled_of_lower (F P : ℝ → ℝ) (U v : ℝ)
    (hCont : Continuous F) (heven : Function.Even F) (hF : Integrable F)
    (hNorm : (∫ u : ℝ, |F u|) ≤ U)
    (hP : IntervalIntegrable (fun u : ℝ => P (2 * u) * log u) volume 0 (1 / 4 : ℝ))
    (hlower : ∀ u ∈ Icc (0 : ℝ) (1 / 2 : ℝ), P u ≤ F u)
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v / u ^ 2) :
    (∫ u : ℝ, |F u| * log |u|) ≤
      v + log 2 * U + 4 * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), P (2 * u) * log u) := by
  let G : ℝ → ℝ := fun u => F (2 * u)
  have hGCont : Continuous G := hCont.comp (continuous_const.mul continuous_id)
  have hGEven : Function.Even G := by
    intro u
    dsimp [G]
    simpa only [mul_neg] using heven (2 * u)
  have hGTail (u : ℝ) (hu : 1 < u) : |G u| ≤ (v / 4) / u ^ 2 := by
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans hu)
    have h := htail (2 * u) (by linarith only [hu])
    dsimp [G]
    convert h using 1 <;> field_simp [hu0] <;> ring
  have hGI := integrableOn_signed_log_of_continuous_tail G hGCont (v / 4) hGTail
  have hLower (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4 : ℝ)) :
      P (2 * u) ≤ G u :=
    hlower (2 * u) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have bound := signed_log_moment_of_lower G (fun u => P (2 * u)) (v / 4)
    (1 / 4 : ℝ) hGEven (by norm_num) (by norm_num) hGI hP hLower hGTail
  have scaled := signed_log_dilation_two F hF
    (integrable_signed_log_of_continuous_even_tail F hCont heven v htail)
  change (∫ u : ℝ, |F (2 * u)| * log |u|) ≤
    2 * (v / 4) + 2 * (∫ u in (0 : ℝ)..(1 / 4 : ℝ), P (2 * u) * log u) at bound
  rw [scaled] at bound
  have normBound := mul_le_mul_of_nonneg_left hNorm
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

/-- Fixed-cutoff norm-coupled quartic signed-log majorant. -/
def coupledTaylorUpper (F0 V mu2 mu4 A6 U : ℝ) : ℝ :=
  V / (4 * π ^ 2) + U * log 2 - F0 * (1 + 2 * log 2) +
    π ^ 2 * mu2 * (log 2 / 3 + 1 / 18) -
      π ^ 4 * mu4 * (log 2 / 60 + 1 / 600) +
        π ^ 6 * A6 * (log 2 / 2520 + 1 / 35280)

end RHFrontier.NormCoupling

#print axioms RHFrontier.NormCoupling.signed_log_dilation_two
#print axioms RHFrontier.NormCoupling.signed_log_coupled_of_lower

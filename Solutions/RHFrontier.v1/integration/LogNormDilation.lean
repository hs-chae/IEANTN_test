/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LogNormCoupling

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.NormCoupling
open RHFrontier.SignedLog RH080Next.Explicit

theorem signed_log_dilation (F : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hF : Integrable F) (hSigned : Integrable (fun u : ℝ => |F u| * log |u|)) :
    (∫ u : ℝ, |F (a * u)| * log |u|) =
      (1 / a) * (∫ u : ℝ, |F u| * log |u|) -
        (log a / a) * (∫ u : ℝ, |F u|) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hAbs : Integrable (fun u : ℝ => |F u|) := by
    simpa only [Real.norm_eq_abs] using hF.norm
  have hSignedA := hSigned.comp_mul_left' ha0
  have hAbsA := hAbs.comp_mul_left' ha0
  have heq : (fun u : ℝ => |F (a * u)| * log |u|) =ᵐ[volume]
      (fun u : ℝ => |F (a * u)| * log |a * u| - log a * |F (a * u)|) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
    have hlog : log |a * u| = log a + log |u| := by
      rw [abs_mul, abs_of_pos ha, Real.log_mul ha0 (abs_ne_zero.mpr hu)]
    rw [hlog]
    ring
  calc
    (∫ u : ℝ, |F (a * u)| * log |u|) =
        ∫ u : ℝ, |F (a * u)| * log |a * u| - log a * |F (a * u)| :=
      integral_congr_ae heq
    _ = (∫ u : ℝ, |F (a * u)| * log |a * u|) -
        log a * (∫ u : ℝ, |F (a * u)|) := by
      rw [integral_sub hSignedA (hAbsA.const_mul (log a)), integral_const_mul]
    _ = (1 / a) * (∫ u : ℝ, |F u| * log |u|) -
        (log a / a) * (∫ u : ℝ, |F u|) := by
      rw [Measure.integral_comp_mul_left (fun u : ℝ => |F u| * log |u|) a,
        Measure.integral_comp_mul_left (fun u : ℝ => |F u|) a]
      simp only [smul_eq_mul, abs_of_pos ha, abs_of_pos (inv_pos.mpr ha), one_div]
      ring

/-- An arbitrary dilation recovers useful signed-log slack from a previously
verified total norm. The lower bound is only required on the scaled cutoff. -/
theorem signed_log_coupled_of_lower_dilation (F P : ℝ → ℝ) (U v a τ : ℝ)
    (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hCont : Continuous F) (heven : Function.Even F) (hF : Integrable F)
    (hNorm : (∫ u : ℝ, |F u|) ≤ U)
    (hP : IntervalIntegrable (fun u : ℝ => P (a * u) * log u) volume 0 τ)
    (hlower : ∀ u ∈ Icc (0 : ℝ) (a * τ), P u ≤ F u)
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v / u ^ 2) :
    (∫ u : ℝ, |F u| * log |u|) ≤
      2 * v / a + log a * U + 2 * a * (∫ u in (0 : ℝ)..τ, P (a * u) * log u) := by
  have haPos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ha0 : a ≠ 0 := ne_of_gt haPos
  let G : ℝ → ℝ := fun u => F (a * u)
  have hGCont : Continuous G := hCont.comp (continuous_const.mul continuous_id)
  have hGEven : Function.Even G := by
    intro u
    dsimp [G]
    simpa only [mul_neg] using heven (a * u)
  have hGTail (u : ℝ) (hu : 1 < u) : |G u| ≤ (v / a ^ 2) / u ^ 2 := by
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans hu)
    have hau : 1 < a * u := by nlinarith only [ha, hu]
    have h := htail (a * u) hau
    dsimp [G]
    convert h using 1 <;> field_simp [ha0, hu0] <;> ring
  have hGI := integrableOn_signed_log_of_continuous_tail G hGCont (v / a ^ 2) hGTail
  have hLower (u : ℝ) (hu : u ∈ Icc (0 : ℝ) τ) : P (a * u) ≤ G u :=
    hlower (a * u) ⟨mul_nonneg (le_of_lt haPos) hu.1,
      mul_le_mul_of_nonneg_left hu.2 (le_of_lt haPos)⟩
  have bound := signed_log_moment_of_lower G (fun u => P (a * u)) (v / a ^ 2)
    τ hGEven hτ hτ1 hGI hP hLower hGTail
  have scaled := signed_log_dilation F a haPos hF
    (integrable_signed_log_of_continuous_even_tail F hCont heven v htail)
  change (∫ u : ℝ, |F (a * u)| * log |u|) ≤
    2 * (v / a ^ 2) + 2 * (∫ u in (0 : ℝ)..τ, P (a * u) * log u) at bound
  rw [scaled] at bound
  have normBound := mul_le_mul_of_nonneg_left hNorm (Real.log_nonneg ha)
  calc
    (∫ u : ℝ, |F u| * log |u|) =
        a * ((1 / a) * (∫ u : ℝ, |F u| * log |u|) -
          (log a / a) * (∫ u : ℝ, |F u|)) + log a * (∫ u : ℝ, |F u|) := by
      field_simp [ha0]
      <;> ring
    _ ≤ a * (2 * (v / a ^ 2) + 2 * (∫ u in (0 : ℝ)..τ, P (a * u) * log u)) +
        log a * U := add_le_add (mul_le_mul_of_nonneg_left bound (le_of_lt haPos))
      normBound
    _ = 2 * v / a + log a * U + 2 * a *
        (∫ u in (0 : ℝ)..τ, P (a * u) * log u) := by
      field_simp [ha0]
      <;> ring

end RHFrontier.NormCoupling

#print axioms RHFrontier.NormCoupling.signed_log_dilation
#print axioms RHFrontier.NormCoupling.signed_log_coupled_of_lower_dilation

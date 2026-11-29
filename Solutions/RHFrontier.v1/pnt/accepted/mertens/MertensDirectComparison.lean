/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research
-/
import ReciprocalMertensConsumers
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RHFrontier.ReciprocalMertens
open Real

theorem tail_le_sqrt {x a : ℝ} (hx : 1 ≤ x) (ha : (1 / 2 : ℝ) ≤ a) :
    x ^ (-a) ≤ (sqrt x)⁻¹ := by
  calc x ^ (-a) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith only [ha])
    _ = (sqrt x)⁻¹ := by rw [Real.rpow_neg (by linarith : 0 ≤ x), ← sqrt_eq_rpow]

theorem r1_coarse {x : ℝ} (hx : 1 ≤ x) : r1 x ≤ 5 / sqrt x := by
  have h1 := tail_le_sqrt hx (le_refl (1 / 2 : ℝ))
  have h2 := tail_le_sqrt hx (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3)
  have h3 := tail_le_sqrt hx (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5)
  have hz : 0 ≤ (sqrt x)⁻¹ := inv_nonneg.mpr (sqrt_nonneg x)
  unfold r1
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  nlinarith only [h1, h2, h3, hz]

theorem r2_coarse {x : ℝ} (hx : 1 ≤ x) : r2 x ≤ 4 / sqrt x := by
  have h1 := tail_le_sqrt hx (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  have h2 := tail_le_sqrt hx (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6)
  have h3 := tail_le_sqrt hx (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10)
  have hz : 0 ≤ (sqrt x)⁻¹ := inv_nonneg.mpr (sqrt_nonneg x)
  unfold r2
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  nlinarith only [h1, h2, h3, hz]

theorem coefficients {L : ℝ} (hL : 35 ≤ L) :
    (L + 1) / L ^ 2 ≤ 2 / L ∧ (L + 4) / L ^ 3 ≤ 2 / L := by
  have hL0 : 0 < L := by linarith only [hL]
  have hs : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg hL0.le (show 0 ≤ L - 1 by linarith)]
  have hs3 : L ^ 2 ≤ L ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1 by linarith)]
  have h4 : 4 * L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ L - 4 by linarith) hL0.le]
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0 < L ^ 2) hL0).mpr
    nlinarith only [hs]
  · apply (div_le_div_iff₀ (by positivity : 0 < L ^ 3) hL0).mpr
    nlinarith only [hs3, h4]

theorem remainder_coarse {x : ℝ} (hx : 1 ≤ x) (hL : 35 ≤ log x) :
    remainder x ≤ 23 / (sqrt x * log x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hL0 : 0 < log x := by linarith only [hL]
  have hr : (100000002 / 100000000 : ℝ) * r1 x + (94 / 100 : ℝ) * r2 x ≤
      10 / sqrt x := by
    have ha := r1_coarse hx
    have hb := r2_coarse hx
    have hz : 0 ≤ (sqrt x)⁻¹ := inv_nonneg.mpr hs.le
    simp only [div_eq_mul_inv] at ha hb ⊢
    nlinarith only [ha, hb, hz]
  have hn : 0 ≤ (100000002 / 100000000 : ℝ) * r1 x + (94 / 100 : ℝ) * r2 x := by
    unfold r1 r2
    positivity
  have hm := mul_le_mul (coefficients hL).1 hr hn
    (show 0 ≤ 2 / log x by positivity)
  have hsq : sqrt x ≤ x := sqrt_le_self_iff.mpr (Or.inr hx)
  have hden : sqrt x * log x ≤ x * log x := mul_le_mul_of_nonneg_right hsq hL0.le
  have ht : (218 / 100 : ℝ) / (x * log x) ≤ 3 / (sqrt x * log x) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (by norm_num : (218 / 100 : ℝ) ≤ 3) (by positivity))
  have he : (2 / log x) * (10 / sqrt x) + 3 / (sqrt x * log x) =
      23 / (sqrt x * log x) := by field_simp; ring
  unfold remainder
  linarith only [hm, ht, he]

theorem full_remainder_coarse {x : ℝ} (hx : 1 ≤ x) (hL : 35 ≤ log x) :
    massRemainder x ≤ 24 / (sqrt x * log x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hL0 : 0 < log x := by linarith only [hL]
  have hc := coefficients hL
  have h1 := mul_le_mul_of_nonneg_right hc.1
    (show 0 ≤ (0.04620999 : ℝ) / sqrt x by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc.2
    (show 0 ≤ (0.04620999 : ℝ) / sqrt x by positivity)
  have he : (2 / log x) * (0.04620999 / sqrt x) +
      (2 / log x) * (0.04620999 / sqrt x) =
      (4 * 0.04620999) / (sqrt x * log x) := by field_simp; ring
  have hsmall : (4 * 0.04620999 : ℝ) / (sqrt x * log x) ≤
      1 / (sqrt x * log x) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have ht := remainder_coarse hx hL
  have he2 : 1 / (sqrt x * log x) + 23 / (sqrt x * log x) =
      24 / (sqrt x * log x) := by ring
  unfold massRemainder
  linarith only [h1, h2, he, hsmall, ht, he2]

/-- Exact direct Lee--Nosal Cor1.3,Eq5 benchmark:3logx/(8πsqrtx),
not the older Schoenfeld3L+4 expression. The entire remainder is controlled. -/
theorem below_direct_lee_nosal {x : ℝ} (hx : 1 ≤ x) (hL : 35 ≤ log x) :
    curve (log (log x)) x < 3 * log x / (8 * π * sqrt x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hs : 0 < sqrt x := sqrt_pos.mpr hx0
  have hL0 : 0 < log x := by linarith only [hL]
  have hlog : 0 ≤ log (log x) := log_nonneg (by linarith only [hL])
  have htheta : (log x - log (log x)) / (8 * π * sqrt x) ≤
      log x / (8 * π * sqrt x) := div_le_div_of_nonneg_right
        (by linarith only [hlog]) (by positivity)
  have hnum : 0 < (log x) ^ 2 - 96 * π := by nlinarith [Real.pi_lt_d4]
  have hm := mul_pos hs hnum
  have htail : 24 / (sqrt x * log x) < 2 * log x / (8 * π * sqrt x) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < sqrt x * log x)
      (by positivity : 0 < 8 * π * sqrt x)).mpr
    nlinarith only [hm]
  have ht := full_remainder_coarse hx hL
  have he : log x / (8 * π * sqrt x) + 2 * log x / (8 * π * sqrt x) =
      3 * log x / (8 * π * sqrt x) := by ring
  unfold curve
  linarith only [htheta, htail, ht, he]

theorem actual_below_direct_lee_nosal (h15 : SourceBFKNW15) (h21 : SourceBFKNW21)
    (hLN : SourceLeeNosalTheta) (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 2657 ≤ x) (hL : 35 ≤ log x) :
    |lambda x - log (log x) - mertensConstant| ≤ curve (log (log x)) x ∧
      curve (log (log x)) x < 3 * log x / (8 * π * sqrt x) := by
  exact ⟨(actual_improved h15 h21 hLN hRH hx hL).1,
    below_direct_lee_nosal (by linarith only [hx]) hL⟩

#print axioms RHFrontier.ReciprocalMertens.tail_le_sqrt
#print axioms RHFrontier.ReciprocalMertens.r1_coarse
#print axioms RHFrontier.ReciprocalMertens.r2_coarse
#print axioms RHFrontier.ReciprocalMertens.coefficients
#print axioms RHFrontier.ReciprocalMertens.remainder_coarse
#print axioms RHFrontier.ReciprocalMertens.full_remainder_coarse
#print axioms RHFrontier.ReciprocalMertens.below_direct_lee_nosal
#print axioms RHFrontier.ReciprocalMertens.actual_below_direct_lee_nosal
end RHFrontier.ReciprocalMertens

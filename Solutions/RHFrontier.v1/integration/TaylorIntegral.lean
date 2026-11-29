/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CosineTaylor

noncomputable section
open Real MeasureTheory
namespace RHFrontier.Taylor

theorem integral_cos_quartic_lower (W : ℝ → ℝ) (u : ℝ)
    (h0 : Integrable W)
    (h2 : Integrable (fun v : ℝ => v ^ 2 * W v))
    (h4 : Integrable (fun v : ℝ => v ^ 4 * W v))
    (h6 : Integrable (fun v : ℝ => v ^ 6 * |W v|)) :
    (∫ v : ℝ, W v) - 2 * π ^ 2 * (∫ v : ℝ, v ^ 2 * W v) * u ^ 2 +
      (2 / 3 : ℝ) * π ^ 4 * (∫ v : ℝ, v ^ 4 * W v) * u ^ 4 -
      (4 / 45 : ℝ) * π ^ 6 * (∫ v : ℝ, v ^ 6 * |W v|) * u ^ 6 ≤
      ∫ v : ℝ, W v * Real.cos (2 * π * u * v) := by
  let a2 : ℝ := 2 * π ^ 2 * u ^ 2
  let a4 : ℝ := (2 / 3 : ℝ) * π ^ 4 * u ^ 4
  let a6 : ℝ := (4 / 45 : ℝ) * π ^ 6 * u ^ 6
  let P : ℝ → ℝ := fun v => W v - a2 * (v ^ 2 * W v) +
    a4 * (v ^ 4 * W v) - a6 * (v ^ 6 * |W v|)
  have hi2 := h2.const_mul a2
  have hi4 := h4.const_mul a4
  have hi6 := h6.const_mul a6
  have hP : Integrable P := ((h0.sub hi2).add hi4).sub hi6
  have hc : Continuous (fun v : ℝ => Real.cos (2 * π * u * v)) := by fun_prop
  have hcos : Integrable (fun v : ℝ => W v * Real.cos (2 * π * u * v)) :=
    h0.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun v => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * π * u * v)))
  have hlower : ∀ v : ℝ, P v ≤ W v * Real.cos (2 * π * u * v) := by
    intro v
    let z : ℝ := 2 * π * u * v
    have hz : |z| ^ 6 = z ^ 6 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    have hb := cos_quartic_remainder z
    have hw : |W v * (Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24))| ≤
        |W v| * z ^ 6 / 720 := by
      rw [abs_mul]
      calc
        |W v| * |Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24)| ≤
            |W v| * (|z| ^ 6 / 720) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |W v| * z ^ 6 / 720 := by rw [hz]; ring
    have heq : P v = W v * (1 - z ^ 2 / 2 + z ^ 4 / 24) -
        |W v| * z ^ 6 / 720 := by
      dsimp [P, a2, a4, a6, z]
      ring
    have hb' := (abs_le.mp hw).1
    rw [heq]
    change W v * (1 - z ^ 2 / 2 + z ^ 4 / 24) - |W v| * z ^ 6 / 720 ≤
      W v * Real.cos z
    nlinarith only [hb']
  have heq : (∫ v : ℝ, P v) = (∫ v : ℝ, W v) -
      a2 * (∫ v : ℝ, v ^ 2 * W v) + a4 * (∫ v : ℝ, v ^ 4 * W v) -
      a6 * (∫ v : ℝ, v ^ 6 * |W v|) := by
    have hs2 := integral_sub h0 hi2
    have ha4 := integral_add (h0.sub hi2) hi4
    have hs6 := integral_sub ((h0.sub hi2).add hi4) hi6
    simp only [Pi.sub_apply, Pi.add_apply] at hs2 ha4 hs6
    rw [ha4, hs2, integral_const_mul, integral_const_mul, integral_const_mul] at hs6
    simpa only [P] using hs6
  have h := integral_mono hP hcos hlower
  rw [heq] at h
  dsimp only [a2, a4, a6] at h
  nlinarith only [h]

#print axioms integral_cos_quartic_lower
end RHFrontier.Taylor

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Proper prime powers transport a finite improvement of ψ to the actual θ.
The main-x and square-root child source bounds are kept separate. In particular,
the published .81 child bound is never extended above its stated finite range.
The source-first finite provider is supplied by the separate source consumer. -/
namespace RHFrontier.PNT.FinitePsiTheta
open Real

noncomputable def root (x : ℝ) (k : ℕ) : ℝ := x ^ ((k : ℝ)⁻¹)

def PublishedPsiBand : Prop := ∀ t : ℝ, 100 ≤ t → t ≤ 5 * 10 ^ (10 : ℕ) →
  -(8 / 10 : ℝ) ≤ (t - Chebyshev.psi t) / sqrt t ∧
    (t - Chebyshev.psi t) / sqrt t ≤ (81 / 100 : ℝ)

def FinitePsiBound : Prop := ∀ t : ℝ, 101 ≤ t → t ≤ 12000 →
  |Chebyshev.psi t - t| ≤ (8033 / 10000 : ℝ) * sqrt t

noncomputable def massLower (c x : ℝ) : ℝ :=
  root x 2 + root x 3 - (81 / 100 : ℝ) * sqrt (root x 2) - c * sqrt (root x 3)

noncomputable def deviationLower (c x : ℝ) : ℝ := massLower c x - (94 / 100 : ℝ) * sqrt x

theorem child_domains {x : ℝ} (hx : (10 : ℝ)^10 ≤ x)
    (hX : x ≤ (12000 : ℝ)^3) :
    (100 ≤ root x 2 ∧ root x 2 ≤ 5 * 10 ^ (10 : ℕ)) ∧
      (101 ≤ root x 3 ∧ root x 3 ≤ 12000) := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  constructor
  · constructor
    · rw [root, le_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num)]
      norm_num at hx ⊢
      linarith only [hx]
    · rw [root, rpow_inv_le_iff_of_pos hx0 (by norm_num) (by norm_num)]
      norm_num at hX ⊢
      linarith only [hX]
  · constructor
    · rw [root, le_rpow_inv_iff_of_pos (by norm_num) hx0 (by norm_num)]
      norm_num at hx ⊢
      linarith only [hx]
    · rw [root, rpow_inv_le_iff_of_pos hx0 (by norm_num) (by norm_num)]
      simpa only [rpow_natCast] using hX

theorem published_lower (h : PublishedPsiBand) {t : ℝ}
    (ht : 100 ≤ t) (hT : t ≤ 5 * 10 ^ (10 : ℕ)) :
    t - (81 / 100 : ℝ) * sqrt t ≤ Chebyshev.psi t := by
  have ht0 : 0 < t := by linarith only [ht]
  have upper := (div_le_iff₀ (sqrt_pos.mpr ht0)).mp (h t ht hT).2
  linarith only [upper]

theorem actual_mass_lower (h : PublishedPsiBand) (finite : FinitePsiBound)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    massLower (8033 / 10000) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := (abs_le.mp (finite (root x 3) d3.1 d3.2)).1
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have powers := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
    Chebyshev.psi (root x 7) ≤ Chebyshev.psi x - Chebyshev.theta x at powers
  have seventh := Chebyshev.psi_nonneg (root x 7)
  unfold massLower
  linarith only [lo2, lo3, powers, seventh]

theorem previous_mass_lower (h : PublishedPsiBand)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    massLower (81 / 100) x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  obtain ⟨d2, d3⟩ := child_domains hx hX
  have lo2 := published_lower h d2.1 d2.2
  have lo3 := published_lower h (show 100 ≤ root x 3 by linarith only [d3.1])
    (show root x 3 ≤ 5 * 10 ^ (10 : ℕ) by linarith only [d3.2])
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have powers := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
    Chebyshev.psi (root x 7) ≤ Chebyshev.psi x - Chebyshev.theta x at powers
  have seventh := Chebyshev.psi_nonneg (root x 7)
  unfold massLower
  linarith only [lo2, lo3, powers, seventh]

theorem exact_mass_gain (x : ℝ) :
    massLower (8033 / 10000) x - massLower (81 / 100) x =
      (67 / 10000 : ℝ) * sqrt (root x 3) := by
  unfold massLower
  ring

theorem mass_gain_positive {x : ℝ} (hx : 0 < x) :
    massLower (81 / 100) x < massLower (8033 / 10000) x := by
  have hr : 0 < root x 3 := rpow_pos_of_pos hx _
  have positive : 0 < (67 / 10000 : ℝ) * sqrt (root x 3) := by positivity
  rw [← exact_mass_gain x] at positive
  linarith only [positive]

theorem actual_theta_deviation (h : PublishedPsiBand) (finite : FinitePsiBound)
    (main : ∀ t : ℝ, 11 < t → t ≤ (10 : ℝ)^19 →
      |t - Chebyshev.psi t| ≤ (94 / 100 : ℝ) * sqrt t)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    deviationLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have mass := actual_mass_lower h finite hx hX
  have mainLower := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  unfold deviationLower
  linarith only [mass, mainLower]

theorem actual_signed_row (h : PublishedPsiBand) (finite : FinitePsiBound)
    {x m : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3)
    (main : m ≤ (x - Chebyshev.psi x) / sqrt x) :
    m * sqrt x + massLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  have mass := actual_mass_lower h finite hx hX
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have mainLower := (le_div_iff₀ (sqrt_pos.mpr hx0)).mp main
  linarith only [mass, mainLower]

theorem actual_theta_strict_previous (h : PublishedPsiBand) (finite : FinitePsiBound)
    (main : ∀ t : ℝ, 11 < t → t ≤ (10 : ℝ)^19 →
      |t - Chebyshev.psi t| ≤ (94 / 100 : ℝ) * sqrt t)
    {x : ℝ} (hx : (10 : ℝ)^10 ≤ x) (hX : x ≤ (12000 : ℝ)^3) :
    deviationLower (81 / 100) x < deviationLower (8033 / 10000) x ∧
      deviationLower (8033 / 10000) x ≤ x - Chebyshev.theta x := by
  constructor
  · have positive := mass_gain_positive (lt_of_lt_of_le (by norm_num) hx)
    unfold deviationLower
    linarith only [positive]
  · exact actual_theta_deviation h finite main hx hX

#print axioms child_domains
#print axioms published_lower
#print axioms actual_mass_lower
#print axioms previous_mass_lower
#print axioms exact_mass_gain
#print axioms mass_gain_positive
#print axioms actual_theta_deviation
#print axioms actual_signed_row
#print axioms actual_theta_strict_previous

end RHFrontier.PNT.FinitePsiTheta

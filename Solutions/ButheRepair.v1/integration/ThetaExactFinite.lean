/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaCoefficientGeometry
import ThetaEventGeometry
import ButheThetaSourceAPI

/-! Exact finite repair from the actual C prefix state. The optimum below is a
supremum at the excluded left limit of the prime 1427, never an attained maximum.
The extension lemma exposes the sole obligation needed beyond this finite run. -/
namespace ButheRepair.ExactFinite
open Real Coefficient EventGeometry

theorem source_prefix_1426 :
    (1352822728744 : ℝ) / 1000000000 ≤ Chebyshev.theta (1426 : ℝ) ∧
    Chebyshev.theta (1426 : ℝ) ≤ 1352822929448 / 1000000000 := by
  have bounds := ThetaPV.Model.ledger_bounds 1426 (by omega)
  rw [ThetaPV.Verified.source_state1426.2.2] at bounds
  norm_num at bounds
  constructor <;> linarith [bounds.1, bounds.2]

theorem optimum_bracket :
    (1963621 : ℝ) / 1000000 < leftObstruction1427 ∧
    leftObstruction1427 < 19636265 / 10000000 :=
  bracket_from_prefix source_prefix_1426.1 source_prefix_1426.2

theorem source_counterexample :
    (195 / 100 : ℝ) * sqrt ((2853 : ℝ) / 2) <
      (2853 : ℝ) / 2 - Chebyshev.theta ((2853 : ℝ) / 2) := by
  have ht := theta_in_last_gap (x := (2853 : ℝ) / 2) (by norm_num) (by norm_num)
  have hu := source_prefix_1426.2
  have hs : sqrt ((2853 : ℝ) / 2) < 3777 / 100 := by
    apply (sqrt_lt' (by norm_num)).2
    norm_num
  rw [ht]
  nlinarith only [hu, hs]

theorem deficit_strict_mono {x y A : ℝ} (hx : 0 < x) (hxy : x < y)
    (hA : 0 ≤ A) : (x - A) / sqrt x < (y - A) / sqrt y := by
  have hy : 0 < y := hx.trans hxy
  apply (div_lt_div_iff₀ (sqrt_pos.mpr hx) (sqrt_pos.mpr hy)).2
  have hd : 0 < sqrt y - sqrt x := sub_pos.mpr (sqrt_lt_sqrt hx.le hxy)
  have hp : 0 < (sqrt y - sqrt x) * (sqrt x * sqrt y + A) :=
    mul_pos hd (by positivity)
  have hi : (x - A) * sqrt y - (y - A) * sqrt x =
      -(sqrt y - sqrt x) * (sqrt x * sqrt y + A) := by
    calc
      _ = ((sqrt x)^2 - A)*sqrt y - ((sqrt y)^2 - A)*sqrt x := by
        rw [sq_sqrt hx.le, sq_sqrt hy.le]
      _ = _ := by ring
  linarith only [hp, hi]

theorem gap_strict {x : ℝ} (hx : 1423 ≤ x) (hX : x < 1427) :
    x - Chebyshev.theta x < leftObstruction1427 * sqrt x := by
  rw [theta_in_last_gap hx hX]
  have h := deficit_strict_mono (by linarith only [hx] : 0 < x) hX
    (Chebyshev.theta_nonneg (1426 : ℝ))
  exact (div_lt_iff₀ (sqrt_pos.mpr (by linarith only [hx] : 0 < x))).mp h

/-- A true outside envelope below R suffices, with no unproved numerical premise
on the exceptional four cells. This lemma also applies to the later 10^19 join. -/
theorem extend_strict {T c : ℝ} (hT : 1427 ≤ T) (hc : c < leftObstruction1427)
    (outside : ∀ x : ℝ, 1427 ≤ x → x ≤ T →
      x - Chebyshev.theta x ≤ c * sqrt x)
    {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ T) :
    x - Chebyshev.theta x < leftObstruction1427 * sqrt x := by
  by_cases hgap : x < 1427
  · exact gap_strict hx hgap
  · exact (outside x (le_of_not_gt hgap) hX).trans_lt
      (mul_lt_mul_of_pos_right hc (sqrt_pos.mpr (by linarith only [hx])))

theorem least_coefficient {T : ℝ} (hT : 1427 ≤ T) {c : ℝ}
    (bound : ∀ x : ℝ, 1423 ≤ x → x ≤ T →
      x - Chebyshev.theta x ≤ c * sqrt x) : leftObstruction1427 ≤ c := by
  have endpoint : (1427 : ℝ) - Chebyshev.theta (1426 : ℝ) ≤ c * sqrt 1427 := by
    apply bound_at_open_cell_limit (a := (1423 : ℝ)) (by norm_num)
    intro x hx hX
    simpa only [theta_in_last_gap hx hX] using bound x hx (hX.le.trans hT)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < sqrt 1427)).2 endpoint

theorem finite_strict {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ 12000) :
    x - Chebyshev.theta x < leftObstruction1427 * sqrt x := by
  apply extend_strict (T := 12000) (c := 195 / 100) (by norm_num)
    (by linarith only [optimum_bracket.1]) _ hx hX
  intro y hy hY
  exact ThetaPV.SourceAPI.theta_upper_195 hy (by linarith only [hY])

/-- R is the least admissible coefficient even though the strict R bound holds
at every point of the closed finite domain. -/
theorem finite_exact_optimum :
    (∀ x : ℝ, 1423 ≤ x → x ≤ 12000 →
      x - Chebyshev.theta x < leftObstruction1427 * sqrt x) ∧
    (∀ c : ℝ, (∀ x : ℝ, 1423 ≤ x → x ≤ 12000 →
      x - Chebyshev.theta x ≤ c * sqrt x) → leftObstruction1427 ≤ c) :=
  ⟨fun _ => finite_strict, fun _ => least_coefficient (by norm_num)⟩

theorem finite_least_onset :
    (∀ x : ℝ, 1427 ≤ x → x ≤ 12000 →
      x - Chebyshev.theta x ≤ (195 / 100 : ℝ) * sqrt x) ∧
    (∀ a : ℝ, a < 1427 → ∃ x : ℝ, a ≤ x ∧ x ≤ 12000 ∧
      (195 / 100 : ℝ) * sqrt x < x - Chebyshev.theta x) := by
  constructor
  · intro x hx hX
    exact ThetaPV.SourceAPI.theta_upper_195 hx (by linarith only [hX])
  · intro a ha
    obtain ⟨x, hax, _, hx, bad⟩ := onset_obstruction source_counterexample ha
    exact ⟨x, hax, by linarith only [hx], bad⟩

#print axioms source_prefix_1426
#print axioms optimum_bracket
#print axioms source_counterexample
#print axioms deficit_strict_mono
#print axioms gap_strict
#print axioms extend_strict
#print axioms least_coefficient
#print axioms finite_strict
#print axioms finite_exact_optimum
#print axioms finite_least_onset
end ButheRepair.ExactFinite

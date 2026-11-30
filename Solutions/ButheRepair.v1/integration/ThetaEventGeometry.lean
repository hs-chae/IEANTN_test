/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! All-real event geometry for the Büthe repair. No numerical premise is discharged here. -/
namespace ButheRepair.EventGeometry
open Real

/-- The normalized deficit increases on any interval with a fixed nonnegative prefix. -/
theorem deficit_mono {x y A : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hA : 0 ≤ A) :
    (x - A) / sqrt x ≤ (y - A) / sqrt y := by
  have hy : 0 < y := hx.trans_le hxy
  apply (div_le_div_iff₀ (sqrt_pos.mpr hx) (sqrt_pos.mpr hy)).2
  have factor : 0 ≤ (sqrt y - sqrt x) * (sqrt x * sqrt y + A) :=
    mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hxy)) (by positivity)
  have identity : (x - A) * sqrt y - (y - A) * sqrt x =
      -(sqrt y - sqrt x) * (sqrt x * sqrt y + A) := by
    calc
      (x - A) * sqrt y - (y - A) * sqrt x =
          ((sqrt x) ^ 2 - A) * sqrt y - ((sqrt y) ^ 2 - A) * sqrt x := by
        rw [sq_sqrt hx.le, sq_sqrt hy.le]
      _ = -(sqrt y - sqrt x) * (sqrt x * sqrt y + A) := by ring
  linarith only [factor, identity]

/-- A left-limit endpoint lower prefix controls every real point of its cell. -/
theorem upper_from_right {x y A c : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hA : 0 ≤ A) (h : y - A ≤ c * sqrt y) :
    x - A ≤ c * sqrt x := by
  have hy : 0 < y := hx.trans_le hxy
  have hybound : (y - A) / sqrt y ≤ c := (div_le_iff₀ (sqrt_pos.mpr hy)).2 h
  exact (div_le_iff₀ (sqrt_pos.mpr hx)).mp ((deficit_mono hx hxy hA).trans hybound)

/-- An earlier strict violation persists while the same nonnegative prefix is held fixed. -/
theorem bad_at_later {x y A c : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hA : 0 ≤ A)
    (bad : c * sqrt x < x - A) : c * sqrt y < y - A := by
  by_contra h
  have hb := upper_from_right hx hxy hA (le_of_not_gt h)
  exact (not_lt_of_ge hb) bad

theorem theta_const_cell {n : ℕ} {x : ℝ} (hx : (n : ℝ) ≤ x)
    (hx' : x < (n : ℝ) + 1) : Chebyshev.theta x = Chebyshev.theta n := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx
  have hf : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx0).2 ⟨hx, hx'⟩
  rw [Chebyshev.theta_eq_theta_coe_floor, hf]

/-- Every cell is half-open; the final endpoint is an explicit separate obligation. -/
theorem theta_upper_from_cells {a b : ℕ} {c : ℝ} (ha : 0 < a)
    (cells : ∀ n : ℕ, a ≤ n → n < b → ∃ lo : ℝ,
      0 ≤ lo ∧ lo ≤ Chebyshev.theta n ∧
        ((n : ℝ) + 1) - lo ≤ c * sqrt ((n : ℝ) + 1))
    (last : (b : ℝ) - Chebyshev.theta b ≤ c * sqrt b)
    {x : ℝ} (hx : (a : ℝ) ≤ x) (hx' : x ≤ (b : ℝ)) :
    x - Chebyshev.theta x ≤ c * sqrt x := by
  by_cases hlast : x = (b : ℝ)
  · simpa only [hlast] using last
  have hxB : x < (b : ℝ) := lt_of_le_of_ne hx' hlast
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hx0 : 0 < x := haR.trans_le hx
  have hfloorA : a ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfloorB : ⌊x⌋₊ < b := (Nat.floor_lt hx0.le).2 hxB
  obtain ⟨lo, hlo, htheta, hend⟩ := cells ⌊x⌋₊ hfloorA hfloorB
  have hf := theta_const_cell (Nat.floor_le hx0.le) (Nat.lt_floor_add_one x)
  have hb := upper_from_right hx0 (Nat.lt_floor_add_one x).le hlo hend
  rw [hf]
  linarith only [htheta, hb]

/-- A violation below the next prime excludes every earlier proposed all-real onset. -/
theorem onset_obstruction {c : ℝ}
    (bad : c * sqrt ((2853 : ℝ) / 2) <
      (2853 : ℝ) / 2 - Chebyshev.theta ((2853 : ℝ) / 2))
    {a : ℝ} (ha : a < 1427) :
    ∃ x : ℝ, a ≤ x ∧ (2853 : ℝ) / 2 ≤ x ∧ x < 1427 ∧
      c * sqrt x < x - Chebyshev.theta x := by
  let m : ℝ := max a (2853 / 2)
  let x : ℝ := (m + 1427) / 2
  have hm : m < 1427 := max_lt ha (by norm_num)
  have ham : a ≤ m := le_max_left _ _
  have hbm : (2853 : ℝ) / 2 ≤ m := le_max_right _ _
  have hmx : m ≤ x := by dsimp [x]; linarith
  have hax : a ≤ x := ham.trans hmx
  have hbx : (2853 : ℝ) / 2 ≤ x := hbm.trans hmx
  have hxb : x < 1427 := by dsimp [x]; linarith
  refine ⟨x, hax, hbx, hxb, ?_⟩
  have h0 : Chebyshev.theta ((2853 : ℝ) / 2) = Chebyshev.theta (1426 : ℕ) :=
    theta_const_cell (by norm_num) (by norm_num)
  have h1 : Chebyshev.theta x = Chebyshev.theta (1426 : ℕ) :=
    theta_const_cell (by norm_num; linarith only [hbx]) (by norm_num; exact hxb)
  rw [h1]
  apply bad_at_later (by norm_num : (0 : ℝ) < 2853 / 2) hbx
    (Chebyshev.theta_nonneg 1426)
  simpa only [h0, Nat.cast_ofNat] using bad

#print axioms deficit_mono
#print axioms upper_from_right
#print axioms bad_at_later
#print axioms theta_const_cell
#print axioms theta_upper_from_cells
#print axioms onset_obstruction

end ButheRepair.EventGeometry

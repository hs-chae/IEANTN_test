/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiCells

/-! A complete real-variable consumer for integer-cell numerical providers.
Every numerical premise remains explicit until the C-source workstream supplies
its proved provider; this module alone is not a completed numerical theorem. -/

namespace RHFrontier.PNT

open Real

theorem psi_real_from_floor_cells {A B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (cells : ∀ n : ℕ, A ≤ n → n ≤ B → ∃ lo hi D : ℝ,
      (lo ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ hi) ∧ 0 ≤ D ∧
        hi - n ≤ D ∧ (n + 1 : ℝ) - lo ≤ D ∧ D ^ 2 ≤ c ^ 2 * n)
    {x : ℝ} (hx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    |Chebyshev.psi x - x| ≤ c * sqrt x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg A).trans hx
  have lowerFloor : A ≤ ⌊x⌋₊ := Nat.le_floor hx
  have upperFloor : ⌊x⌋₊ ≤ B := by simpa using Nat.floor_mono hxB
  obtain ⟨lo, hi, D, bounds, nonneg, upper, lower, square⟩ :=
    cells ⌊x⌋₊ lowerFloor upperFloor
  have step : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) :=
    Chebyshev.psi_eq_psi_coe_floor x
  apply cell_error_from_squared_budget (n := (⌊x⌋₊ : ℝ)) (lo := lo) (hi := hi)
    (D := D) (Nat.cast_nonneg _) (Nat.floor_le hx0) (Nat.lt_floor_add_one x).le
    _ nonneg hc upper lower square
  simpa only [step] using bounds

#print axioms psi_real_from_floor_cells

theorem psi_0804_from_milli_prefix {A B : ℕ} (lo hi milli : ℕ → ℕ)
    (bounds : ∀ n : ℕ, A ≤ n → n ≤ B →
      (lo n : ℝ) / 1000000000 ≤ Chebyshev.psi n ∧
        Chebyshev.psi n ≤ (hi n : ℝ) / 1000000000)
    (checked : ∀ n : ℕ, A ≤ n → n ≤ B →
      hi n ≤ 1000000000 * n + 1000000 * milli n ∧
        1000000000 * (n + 1) ≤ lo n + 1000000 * milli n ∧
          (250 * milli n) ^ 2 ≤ 201000 ^ 2 * n)
    {x : ℝ} (hx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    |Chebyshev.psi x - x| ≤ (201 / 250 : ℝ) * sqrt x := by
  apply psi_real_from_floor_cells (A := A) (B := B) (by norm_num) _ hx hxB
  intro n hnA hnB
  obtain ⟨upper, lower, square⟩ := checked n hnA hnB
  refine ⟨(lo n : ℝ) / 1000000000, (hi n : ℝ) / 1000000000,
    (milli n : ℝ) / 1000, bounds n hnA hnB, by positivity, ?_, ?_, ?_⟩
  · have casted : (hi n : ℝ) ≤ 1000000000 * (n : ℝ) + 1000000 * (milli n : ℝ) :=
      by exact_mod_cast upper
    linarith only [casted]
  · have casted : 1000000000 * ((n : ℝ) + 1) ≤
        (lo n : ℝ) + 1000000 * (milli n : ℝ) := by exact_mod_cast lower
    linarith only [casted]
  · have casted : (250 * (milli n : ℝ)) ^ 2 ≤ 201000 ^ 2 * (n : ℝ) :=
      by exact_mod_cast square
    nlinarith only [casted]

#print axioms psi_0804_from_milli_prefix

end RHFrontier.PNT

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiConsumer

/-! Endpoint normalization retains the upper endpoint's larger square root.
The numerical program therefore need not divide both signed errors by the
smaller left-endpoint square root. No numerical result is assumed here. -/

namespace RHFrontier.PNT

open Real

theorem normalized_right_endpoint {x y lo c : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) (hlo : 0 ≤ lo)
    (budget : y - lo ≤ c * sqrt y) : x - lo ≤ c * sqrt x := by
  have hy0 : 0 ≤ y := hy.le
  have hroots : sqrt x ≤ sqrt y := sqrt_le_sqrt hxy
  have rootpos : 0 < sqrt y := sqrt_pos.mpr hy
  have factor : 0 ≤ (sqrt y - sqrt x) * (sqrt x * sqrt y + lo) :=
    mul_nonneg (sub_nonneg.mpr hroots) (by positivity)
  have identity : (x - lo) * sqrt y - (y - lo) * sqrt x =
      -(sqrt y - sqrt x) * (sqrt x * sqrt y + lo) := by
    calc
      (x - lo) * sqrt y - (y - lo) * sqrt x =
          ((sqrt x) ^ 2 - lo) * sqrt y - ((sqrt y) ^ 2 - lo) * sqrt x := by
        rw [sq_sqrt hx, sq_sqrt hy0]
      _ = -(sqrt y - sqrt x) * (sqrt x * sqrt y + lo) := by ring
  have mono : (x - lo) * sqrt y ≤ (y - lo) * sqrt x := by
    linarith only [factor, identity]
  have endpoint := mul_le_mul_of_nonneg_right budget (sqrt_nonneg x)
  apply (mul_le_mul_iff_left₀ rootpos).mp
  nlinarith only [mono, endpoint]

#print axioms normalized_right_endpoint

theorem cell_error_from_endpoint_budgets {n x lo hi s c : ℝ}
    (hn : 0 ≤ n) (hx : n ≤ x) (hxy : x ≤ n + 1) (hlo : 0 ≤ lo)
    (bounds : lo ≤ s ∧ s ≤ hi) (hc : 0 ≤ c)
    (left : hi - n ≤ c * sqrt n) (right : n + 1 - lo ≤ c * sqrt (n + 1)) :
    |s - x| ≤ c * sqrt x := by
  apply abs_le.mpr
  constructor
  · have normalized := normalized_right_endpoint (hn.trans hx) hxy
      (by linarith : 0 < n + 1) hlo right
    linarith only [normalized, bounds.1]
  · have normalized := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) hc
    linarith only [normalized, left, bounds.2, hx]

#print axioms cell_error_from_endpoint_budgets

theorem psi_real_from_endpoint_cells {A B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (cells : ∀ n : ℕ, A ≤ n → n ≤ B → ∃ lo hi : ℝ,
      0 ≤ lo ∧ (lo ≤ Chebyshev.psi n ∧ Chebyshev.psi n ≤ hi) ∧
        hi - n ≤ c * sqrt n ∧ (n + 1 : ℝ) - lo ≤ c * sqrt (n + 1))
    {x : ℝ} (hx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    |Chebyshev.psi x - x| ≤ c * sqrt x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg A).trans hx
  have lowerFloor : A ≤ ⌊x⌋₊ := Nat.le_floor hx
  have upperFloor : ⌊x⌋₊ ≤ B := by simpa using Nat.floor_mono hxB
  obtain ⟨lo, hi, nonneg, bounds, upper, lower⟩ :=
    cells ⌊x⌋₊ lowerFloor upperFloor
  have step : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) :=
    Chebyshev.psi_eq_psi_coe_floor x
  apply cell_error_from_endpoint_budgets (n := (⌊x⌋₊ : ℝ)) (lo := lo) (hi := hi)
    (Nat.cast_nonneg _) (Nat.floor_le hx0) (Nat.lt_floor_add_one x).le
    nonneg _ hc upper lower
  simpa only [step] using bounds

#print axioms psi_real_from_endpoint_cells

theorem psi_08033_from_milli_endpoints {A B : ℕ} (lo hi ml mr : ℕ → ℕ)
    (bounds : ∀ n : ℕ, A ≤ n → n ≤ B →
      (lo n : ℝ) / 1000000000 ≤ Chebyshev.psi n ∧
        Chebyshev.psi n ≤ (hi n : ℝ) / 1000000000)
    (checked : ∀ n : ℕ, A ≤ n → n ≤ B →
      hi n ≤ 1000000000 * n + 1000000 * ml n ∧
        1000000000 * (n + 1) ≤ lo n + 1000000 * mr n ∧
          (10 * ml n) ^ 2 ≤ 8033 ^ 2 * n ∧
            (10 * mr n) ^ 2 ≤ 8033 ^ 2 * (n + 1))
    {x : ℝ} (hx : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    |Chebyshev.psi x - x| ≤ (8033 / 10000 : ℝ) * sqrt x := by
  apply psi_real_from_endpoint_cells (A := A) (B := B) (by norm_num) _ hx hxB
  intro n hnA hnB
  obtain ⟨upper, lower, leftsq, rightsq⟩ := checked n hnA hnB
  refine ⟨(lo n : ℝ) / 1000000000, (hi n : ℝ) / 1000000000,
    by positivity, bounds n hnA hnB, ?_, ?_⟩
  · have casted : (10 * (ml n : ℝ)) ^ 2 ≤ 8033 ^ 2 * (n : ℝ) :=
      by exact_mod_cast leftsq
    have normalized : (ml n : ℝ) / 1000 ≤ (8033 / 10000 : ℝ) * sqrt n := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
      nlinarith only [casted]
    have integerBound : (hi n : ℝ) ≤
        1000000000 * (n : ℝ) + 1000000 * (ml n : ℝ) := by exact_mod_cast upper
    linarith only [integerBound, normalized]
  · have casted : (10 * (mr n : ℝ)) ^ 2 ≤ 8033 ^ 2 * ((n : ℝ) + 1) :=
      by exact_mod_cast rightsq
    have normalized : (mr n : ℝ) / 1000 ≤
        (8033 / 10000 : ℝ) * sqrt ((n : ℝ) + 1) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      nlinarith only [casted]
    have integerBound : 1000000000 * ((n : ℝ) + 1) ≤
        (lo n : ℝ) + 1000000 * (mr n : ℝ) := by exact_mod_cast lower
    linarith only [integerBound, normalized]

#print axioms psi_08033_from_milli_endpoints

end RHFrontier.PNT

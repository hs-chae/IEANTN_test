/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib

/-! An all-real bound must control the excluded right endpoint's left limit.
The obstruction is a supremum constraint; the theta value at the prime endpoint
itself includes a jump and is deliberately not substituted for its left prefix. -/
namespace ButheRepair.Coefficient
open Real Set

theorem bound_at_open_cell_limit {a b A c : ℝ} (hab : a < b)
    (h : ∀ x : ℝ, a ≤ x → x < b → x - A ≤ c * sqrt x) :
    b - A ≤ c * sqrt b := by
  have hclosed : IsClosed {x : ℝ | x - A ≤ c * sqrt x} :=
    isClosed_le (continuous_id.sub continuous_const)
      (continuous_const.mul Real.continuous_sqrt)
  have hb : b ∈ closure (Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  exact (closure_minimal (fun x hx => h x hx.1 hx.2) hclosed) hb

noncomputable def leftObstruction1427 : ℝ :=
  (1427 - Chebyshev.theta (1426 : ℝ)) / sqrt 1427

theorem coefficient_ge_left_obstruction {c : ℝ}
    (h : ∀ x : ℝ, 1423 ≤ x → x ≤ 10 ^ (19 : ℕ) →
      x - Chebyshev.theta x ≤ c * sqrt x) : leftObstruction1427 ≤ c := by
  have endpoint : (1427 : ℝ) - Chebyshev.theta (1426 : ℝ) ≤ c * sqrt 1427 := by
    apply bound_at_open_cell_limit (a := (1426 : ℝ)) (by norm_num)
    intro x hx hx'
    have hf : ⌊x⌋₊ = 1426 := (Nat.floor_eq_iff (by linarith : 0 ≤ x)).2
      ⟨by norm_num; exact hx, by norm_num; exact hx'⟩
    have ht : Chebyshev.theta x = Chebyshev.theta (1426 : ℝ) := by
      rw [Chebyshev.theta_eq_theta_coe_floor, hf, Nat.cast_ofNat]
    have hb : x ≤ (10 : ℝ) ^ (19 : ℕ) := by
      have : (1427 : ℝ) ≤ 10 ^ (19 : ℕ) := by norm_num
      exact hx'.le.trans this
    simpa only [ht] using h x (by linarith only [hx]) hb
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < sqrt 1427)).2 endpoint

/-- Only the three composites after 1423 are excluded; no prime list is assumed. -/
theorem primes_in_last_gap :
    ∀ n ∈ Finset.Icc 1423 1426, Nat.primesLE n = Nat.primesLE 1426 := by
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  ext p
  simp only [Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, prime⟩
    exact ⟨hp.trans hn'.2, prime⟩
  · rintro ⟨hp, prime⟩
    refine ⟨?_, prime⟩
    by_contra h
    have hlow : 1424 ≤ p := by omega
    interval_cases p <;> norm_num at prime

theorem theta_in_last_gap {x : ℝ} (hx : 1423 ≤ x) (hx' : x < 1427) :
    Chebyshev.theta x = Chebyshev.theta (1426 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hl : 1423 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hu : ⌊x⌋₊ < 1427 := (Nat.floor_lt hx0).2 hx'
  have hset := primes_in_last_gap ⌊x⌋₊ (Finset.mem_Icc.mpr ⟨hl, by omega⟩)
  simp only [Chebyshev.theta_eq_sum_primesLE, hset,
    show ⌊(1426 : ℝ)⌋₊ = 1426 by norm_num]

/-- A certified signed source-prefix enclosure gives a rigorous optimum bracket. -/
theorem bracket_from_prefix
    (lower : (1352822728744 : ℝ) / 1000000000 ≤ Chebyshev.theta (1426 : ℝ))
    (upper : Chebyshev.theta (1426 : ℝ) ≤ 1352822929448 / 1000000000) :
    (1963621 : ℝ) / 1000000 < leftObstruction1427 ∧
      leftObstruction1427 < 19636265 / 10000000 := by
  have hp : (0 : ℝ) < sqrt 1427 := by positivity
  have hs : (sqrt (1427 : ℝ)) ^ 2 = 1427 := sq_sqrt (by norm_num)
  unfold leftObstruction1427
  constructor
  · apply (lt_div_iff₀ hp).2
    have hn : ((1963621 : ℝ) / 1000000 * sqrt 1427) ^ 2 <
        (1427 - 1352822929448 / 1000000000) ^ 2 := by
      rw [mul_pow, hs]
      norm_num
    have ht := (sq_lt_sq₀ (by positivity : (0 : ℝ) ≤
      1963621 / 1000000 * sqrt 1427)
      (by norm_num : (0 : ℝ) ≤ 1427 - 1352822929448 / 1000000000)).mp hn
    linarith only [upper, ht]
  · apply (div_lt_iff₀ hp).2
    have hn : (1427 - (1352822728744 : ℝ) / 1000000000) ^ 2 <
        (19636265 / 10000000 * sqrt 1427) ^ 2 := by
      rw [mul_pow, hs]
      norm_num
    have ht := (sq_lt_sq₀
      (by norm_num : (0 : ℝ) ≤ 1427 - 1352822728744 / 1000000000)
      (by positivity : (0 : ℝ) ≤ 19636265 / 10000000 * sqrt 1427)).mp hn
    linarith only [lower, ht]

#print axioms bound_at_open_cell_limit
#print axioms coefficient_ge_left_obstruction
#print axioms primes_in_last_gap
#print axioms theta_in_last_gap
#print axioms bracket_from_prefix

end ButheRepair.Coefficient

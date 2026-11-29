/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ivy
-/
import IEANTN.Nodes.Buthe.v2.Conclusions
import Mathlib.Tactic

/-!
An algebraic endpoint obstruction to the printed general Lemma 3.
This proves no numerical assertion at 10^7. Independent directed computations
are evidence at a different trust level. Original node statements are unchanged.
-/
namespace RHFrontier.ButheEndpoint
open IEANTN

theorem endpoint_identity (a th pi li L s : ℝ) (hL : L ≠ 0) (hs : s ≠ 0) :
    (li - pi) / (s / L) =
      (a - th) / s - (pi - li + (a - th) / L) * L / s := by
  field_simp
  <;> ring

theorem necessary_endpoint_band (h : Buthe.v2.lemma_3_bounds)
    (a b c C : ℝ) (ha : (10 : ℝ) ^ (7 : ℕ) ≤ a) (h12 : 12 < a)
    (hab : a < b) (hc : c ≤ 0) (hC : 0 ≤ C)
    (band : ∀ x ∈ Set.Icc a b,
      c ≤ (x - Chebyshev.theta x) / Real.sqrt x ∧
      (x - Chebyshev.theta x) / Real.sqrt x ≤ C) :
    -2 * Buthe.v2.lemma3A a * Real.log a / Real.sqrt a ≤
        2 * C / Real.log a * (1 + 5 / Real.log a) ∧
      2 * c / Real.log a * (1 + 5 / Real.log a) ≤
        -2 * Buthe.v2.lemma3A a * Real.log a / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hL : Real.log a ≠ 0 := ne_of_gt (Real.log_pos ha1)
  have hs : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha0)
  have habig : (10 : ℝ) ^ (7 : ℕ) < b := lt_of_le_of_lt ha hab
  have hpoint : a ∈ Set.Icc (max a ((10 : ℝ) ^ (7 : ℕ))) b := by
    exact ⟨by simp [max_eq_left ha], le_of_lt hab⟩
  have bounds := h a b c C habig h12 hab hc hC band a hpoint
  have identity := endpoint_identity a (Chebyshev.theta a) (primeCounting a)
    (li a) (Real.log a) (Real.sqrt a) hL hs
  change (li a - primeCounting a) / (Real.sqrt a / Real.log a) =
    (a - Chebyshev.theta a) / Real.sqrt a -
      Buthe.v2.lemma3A a * Real.log a / Real.sqrt a at identity
  simp only [div_eq_mul_inv] at identity bounds ⊢
  constructor <;> nlinarith [bounds.1, bounds.2]

theorem refutes_of_endpoint_margin
    (a b c C : ℝ) (ha : (10 : ℝ) ^ (7 : ℕ) ≤ a) (h12 : 12 < a)
    (hab : a < b) (hc : c ≤ 0) (hC : 0 ≤ C)
    (band : ∀ x ∈ Set.Icc a b,
      c ≤ (x - Chebyshev.theta x) / Real.sqrt x ∧
      (x - Chebyshev.theta x) / Real.sqrt x ≤ C)
    (margin : 2 * C / Real.log a * (1 + 5 / Real.log a) <
      -2 * Buthe.v2.lemma3A a * Real.log a / Real.sqrt a) :
    ¬ Buthe.v2.lemma_3_bounds := by
  intro h
  exact (not_lt_of_ge (necessary_endpoint_band h a b c C ha h12 hab hc hC band).1)
    margin

end RHFrontier.ButheEndpoint

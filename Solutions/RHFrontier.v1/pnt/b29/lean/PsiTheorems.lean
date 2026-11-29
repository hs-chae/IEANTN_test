/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PsiModel

namespace PsiFast
open scoped ArithmeticFunction
open Finset

theorem psi_succ (n : ℕ) :
    Chebyshev.psi ((n+1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) + Λ (n+1) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  rw [← Nat.range_succ_eq_Icc_zero, ← Nat.range_succ_eq_Icc_zero, sum_range_succ]

theorem inc_bounds (n : ℕ) (hn : n ≤ 16383) :
    ((inc log8 (label n)).1 : ℝ) / S ≤ Λ n ∧
    Λ n ≤ (((inc log8 (label n)).1 : ℝ) + 896 * (inc log8 (label n)).2) / S := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases H : IsPrimePow n
  · have P := Nat.minFac_prime H.ne_one
    have Z : n.minFac ≠ 0 := P.ne_zero
    simp only [label, H, ite_true, inc, Z, ite_false, Nat.cast_one, mul_one, S]
    exact log8_spec _ P.two_le ((Nat.minFac_le H.pos).trans hn)
  · simp [label, H, inc]

theorem totals_bounds (n : ℕ) (hn : n ≤ 16383) :
    ((totals log8 label n).1 : ℝ) / S ≤ Chebyshev.psi n ∧
    Chebyshev.psi n ≤ (((totals log8 label n).1 : ℝ) + 896 * (totals log8 label n).2) / S := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := inc_bounds (n+1) hn
    rw [psi_succ]
    simp only [totals, addInc, Nat.cast_add]
    constructor <;> simp only [S, Nat.cast_ofNat] at * <;> linarith

theorem up_mul (q a : ℕ) (hq : 0 < q) : a ≤ q * up q a := by
  unfold up
  have h := Nat.mod_lt (a+q-1) hq
  have H := Nat.mod_add_div (a+q-1) q
  omega

theorem upper_dist (n : ℕ) (hn : n ≤ 16383) :
    Chebyshev.psi n - n ≤ (above n (totals log8 label n) : ℝ) / S := by
  have h := (totals_bounds n hn).2
  have g : (totals log8 label n).1 + 896*(totals log8 label n).2 ≤ S*n + above n (totals log8 label n) := by unfold above; omega
  have g' := (Nat.cast_le (α := ℝ)).mpr g
  push_cast at g'
  simp only [S, Nat.cast_ofNat] at h g' ⊢
  linarith

theorem lower_dist (n : ℕ) (hn : n ≤ 16383) :
    (n : ℝ) + 1 - Chebyshev.psi n ≤ (below n (totals log8 label n) : ℝ) / S := by
  have h := (totals_bounds n hn).1
  have g : S*(n+1) ≤ (totals log8 label n).1 + below n (totals log8 label n) := by unfold below; omega
  have g' := (Nat.cast_le (α := ℝ)).mpr g
  push_cast at g'
  simp only [S, Nat.cast_ofNat] at h g' ⊢
  linarith

theorem sqrt_bound {a b k : ℕ} (h : a^2 ≤ b^2*k) :
    (a : ℝ) ≤ (b : ℝ) * Real.sqrt k := by
  have H : (a : ℝ)^2 ≤ (b : ℝ)^2 * (k : ℝ) := by exact_mod_cast h
  have hK : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (by positivity)
  have hg : ((b : ℝ) * Real.sqrt (k : ℝ))^2 = (b : ℝ)^2 * k := by rw [mul_pow, hK]
  have hf : 0 ≤ (b : ℝ) * Real.sqrt (k : ℝ) := by positivity
  exact le_of_sq_le_sq (H.trans_eq hg.symm) hf

theorem abs_of_endpoint {p c a b x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : 1 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hl : p - a ≤ c * Real.sqrt a) (hr : b - p ≤ c * Real.sqrt b) :
    |p - x| ≤ c * Real.sqrt x := by
  have hx : 1 ≤ x := ha.trans hax
  have hb : 1 ≤ b := hx.trans hxb
  have hx' : 0 ≤ x := by linarith
  have hb' : 0 ≤ b := by linarith
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have h2 : Real.sqrt x ≤ Real.sqrt b := Real.sqrt_le_sqrt hxb
  have h3 : c * (Real.sqrt b - Real.sqrt x) ≤ b-x := calc
    _ ≤ (Real.sqrt b + Real.sqrt x) * (Real.sqrt b - Real.sqrt x) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg b]) (by linarith)
    _ = b-x := by nlinarith only [Real.sq_sqrt hx', Real.sq_sqrt hb']
  have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hax) hc
  rw [abs_le]
  constructor <;> linarith

theorem floor_cell (x : ℝ) (hx : 0 ≤ x) :
    let n := ⌊x⌋₊
    (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 ∧ Chebyshev.psi x = Chebyshev.psi n :=
  ⟨Nat.floor_le hx, Nat.lt_floor_add_one x, Chebyshev.psi_eq_psi_coe_floor x⟩

theorem from_cells (A B : ℕ) (hA : 1 ≤ A) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : ∀ n : ℕ, A ≤ n → n ≤ B →
      Chebyshev.psi n - n ≤ c * Real.sqrt n ∧
      (n : ℝ) + 1 - Chebyshev.psi n ≤ c * Real.sqrt ((n : ℝ) + 1))
    (x : ℝ) (hxA : (A : ℝ) ≤ x) (hxB : x < (B : ℝ)+1) :
    |Chebyshev.psi x - x| ≤ c * Real.sqrt x := by
  have hx : 0 ≤ x := (Nat.cast_nonneg A).trans hxA
  obtain ⟨hl,hr,hp⟩ := floor_cell x hx
  let n := ⌊x⌋₊
  have hAn : A ≤ n := (Nat.le_floor_iff hx).2 hxA
  have hBn : n ≤ B := by
    have h' : (n : ℝ) < (B : ℝ)+1 := hl.trans_lt hxB
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  obtain ⟨H1,H2⟩ := h n hAn hBn
  rw [hp]
  exact abs_of_endpoint hc hc' (by exact_mod_cast hA.trans hAn) hl hr.le H1 H2

theorem tight (x : ℝ) (hA : 17 ≤ x) (hB : x < 16384) :
    |Chebyshev.psi x - x| ≤ (803236/1000000 : ℝ) * Real.sqrt x := by
  refine from_cells 17 16383 (by decide) _ (by norm_num) (by norm_num) ?_ x (by exact_mod_cast hA) (by norm_num; exact hB)
  · intro n hn hN
    have H := cells n (by omega) hN
    have ht : tightCell n (totals log8 label n) = true := by
      simp only [cellOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at H
      exact H.2.resolve_left (by omega)
    simp only [tightCell, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hl := sqrt_bound ht.1
    have hr := sqrt_bound ht.2
    have g1 := up_mul 1000 (above n (totals log8 label n)) (by decide)
    have g2 := up_mul 1000 (below n (totals log8 label n)) (by decide)
    have g1' := (Nat.cast_le (α := ℝ)).mpr g1
    have g2' := (Nat.cast_le (α := ℝ)).mpr g2
    push_cast at g1' g2' hr
    norm_num at hl hr
    have e1 := upper_dist n hN
    have e2 := lower_dist n hN
    norm_num [S] at e1 e2
    exact ⟨by linarith, by linarith⟩

theorem original_endpoint (x : ℝ) (hA : 101 ≤ x) (hB : x < 12001) :
    |Chebyshev.psi x - x| ≤ (8033/10000 : ℝ) * Real.sqrt x := by
  refine (tight x (by linarith) (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

theorem original_0804 (x : ℝ) (hA : 101 ≤ x) (hB : x < 10001) :
    |Chebyshev.psi x - x| ≤ (201/250 : ℝ) * Real.sqrt x := by
  refine (tight x (by linarith) (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

#print axioms tight
end PsiFast

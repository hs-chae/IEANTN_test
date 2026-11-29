/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import BetterLog
import PsiTheorems

namespace PsiFast
open scoped ArithmeticFunction

def above78 (n : ℕ) (v : ℕ × ℕ) : ℕ := v.1 + 78 * v.2 - S*n

def cellNum (n : ℕ) : ℕ := if n = 1422 then 803235 else 800000

def betterCell (n : ℕ) (v : ℕ × ℕ) : Bool :=
  let l := up 1000 (above78 n v)
  let r := up 1000 (below n v)
  n < 17 || (l ≤ 4294967295 && r ≤ 4294967295 &&
    l^2 ≤ (cellNum n)^2*n && r^2 ≤ (cellNum n)^2*(n+1))

def betterResult := scan log3 label betterCell 16382 2 (0,0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem betterResult_ok : betterResult.1 = 0 := by
  decide +kernel

theorem betterInit : totals log3 label 1 = (0,0) := by decide

theorem betterCellsOf (ok : betterResult.1 = 0) (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 16383) :
    betterCell n (totals log3 label n) = true :=
  (scan_spec log3 label betterCell 16382 2 (by decide) (by
    change (scan log3 label betterCell 16382 2 (totals log3 label 1)).1 = 0
    rw [betterInit]
    exact ok)).2 n hn (by omega)

theorem inc_bounds3 (n : ℕ) (hn : n ≤ 16383) :
    ((inc log3 (label n)).1 : ℝ) / S ≤ Λ n ∧
    Λ n ≤ (((inc log3 (label n)).1 : ℝ) + 78 * (inc log3 (label n)).2) / S := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases H : IsPrimePow n
  · have P := Nat.minFac_prime H.ne_one
    have Z : n.minFac ≠ 0 := P.ne_zero
    simp only [label, H, ite_true, inc, Z, ite_false, Nat.cast_one, mul_one, S]
    exact log3_spec _ P.two_le ((Nat.minFac_le H.pos).trans hn)
  · simp [label, H, inc]

theorem totals_bounds3 (n : ℕ) (hn : n ≤ 16383) :
    ((totals log3 label n).1 : ℝ) / S ≤ Chebyshev.psi n ∧
    Chebyshev.psi n ≤ (((totals log3 label n).1 : ℝ) + 78 * (totals log3 label n).2) / S := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := inc_bounds3 (n+1) hn
    rw [psi_succ]
    simp only [totals, addInc, Nat.cast_add]
    constructor <;> simp only [S, Nat.cast_ofNat] at * <;> linarith

theorem betterEndpointsOf (ok : betterResult.1 = 0) (n : ℕ) (hn : 17 ≤ n) (hN : n ≤ 16383) :
    Chebyshev.psi n - n ≤ ((cellNum n : ℝ)/1000000) * Real.sqrt n ∧
    (n : ℝ) + 1 - Chebyshev.psi n ≤ ((cellNum n : ℝ)/1000000) * Real.sqrt ((n : ℝ)+1) := by
  let v := totals log3 label n
  have H : betterCell n v = true := betterCellsOf ok n (by omega) hN
  simp only [betterCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hn,
    false_or] at H
  obtain ⟨⟨⟨_,_⟩,hl⟩,hr⟩ := H
  have hl' := sqrt_bound hl
  have hr' := sqrt_bound hr
  have g1 := (Nat.cast_le (α := ℝ)).mpr (up_mul 1000 (above78 n v) (by decide))
  have g2 := (Nat.cast_le (α := ℝ)).mpr (up_mul 1000 (below n v) (by decide))
  have g3 : v.1 + 78*v.2 ≤ S*n + above78 n v := by unfold above78; omega
  have g4 : S*(n+1) ≤ v.1 + below n v := by unfold below; omega
  have g3' := (Nat.cast_le (α := ℝ)).mpr g3
  have g4' := (Nat.cast_le (α := ℝ)).mpr g4
  push_cast at g1 g2 g3' g4' hr'
  obtain ⟨he, hf⟩ := totals_bounds3 n hN
  change (v.1 : ℝ) / S ≤ Chebyshev.psi n at he
  change Chebyshev.psi n ≤ ((v.1 : ℝ) + 78 * v.2) / S at hf
  norm_num [S] at he hf g3' g4'
  constructor <;> linarith only [hl',hr',g1,g2,g3',g4',he,hf]

theorem improvedOf (ok : betterResult.1 = 0) (x : ℝ) (hA : 17 ≤ x) (hB : x < 16384) :
    |Chebyshev.psi x - x| ≤ (803235/1000000 : ℝ) * Real.sqrt x := by
  refine from_cells 17 16383 (by decide) _ (by norm_num) (by norm_num) ?_ x
    (by exact_mod_cast hA) (by norm_num; exact hB)
  intro n hn hN
  obtain ⟨hl,hr⟩ := betterEndpointsOf ok n hn hN
  have H : (cellNum n : ℝ)/1000000 ≤ 803235/1000000 := by
    unfold cellNum; split <;> norm_num
  exact ⟨hl.trans (mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)),
    hr.trans (mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _))⟩

theorem improved (x : ℝ) (hA : 17 ≤ x) (hB : x < 16384) :
    |Chebyshev.psi x - x| ≤ (803235/1000000 : ℝ) * Real.sqrt x :=
  improvedOf betterResult_ok x hA hB

theorem outside_critical (x : ℝ) (hA : 17 ≤ x) (hB : x < 16384)
    (h : ⌊x⌋₊ ≠ 1422) :
    |Chebyshev.psi x - x| ≤ (4/5 : ℝ) * Real.sqrt x := by
  have hx : 0 ≤ x := by linarith
  obtain ⟨hl,hr,hp⟩ := floor_cell x hx
  let n := ⌊x⌋₊
  have hAn : 17 ≤ n := (Nat.le_floor_iff hx).2 (by exact_mod_cast hA)
  have hBn : n ≤ 16383 := by
    have h' : (n : ℝ) < 16384 := hl.trans_lt hB
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  obtain ⟨H1,H2⟩ := betterEndpointsOf betterResult_ok n hAn hBn
  have hi : ((cellNum n : ℝ)/1000000) = 4/5 := by
    change n ≠ 1422 at h
    simp only [cellNum, ite_eq_right h]
    norm_num
  rw [hi] at H1 H2
  rw [hp]
  exact abs_of_endpoint (by norm_num) (by norm_num)
    (by exact_mod_cast (by omega : 1 ≤ n)) hl hr.le H1 H2

#print axioms improved
end PsiFast

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiThetaChildren

/-! First-block refinement of the Costa--Pereira inequalities. These five
generic lemmas reproduce the independently kernel-checked A04 construction;
no numerical Table1, external source input, or experimental outcome is changed.
Retaining this correction prevents a loose child-only bound from being
presented as superior to a stronger already available prime-power transfer. -/
namespace RHFrontier.PNT.FirstBlock
open Real Nat Finset FinitePsiTheta
open scoped BigOperators

noncomputable def b (x : ℝ) (k : ℕ) := Chebyshev.theta (root x k)
noncomputable def block (x : ℝ) (n : ℕ) := b x (6*n-1) - b x (6*n) + b x (6*n+1)

theorem root_antitone {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    root x n ≤ root x m := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact inv_anti₀ hm' (by exact_mod_cast hmn)

theorem b_antitone {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    b x n ≤ b x m := by
  exact Chebyshev.theta_mono (root_antitone hx hm hmn)

theorem psi_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) {N : ℕ}
    (hN : ⌊log (root x n) / Real.log 2⌋₊ ≤ N) :
    Chebyshev.psi (root x n) = ∑ k ∈ Icc 1 N, b x (n * k) := by
  rw [Chebyshev.psi_eq_sum_theta' (show 0 ≤ root x n from Real.rpow_nonneg hx _) hN]
  simp_rw [one_div, b, root, cast_mul, mul_inv_rev, mul_comm, ← rpow_mul hx]

theorem sum_b_eq (x : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 (1 + 6 * N), b x n =
      b x 1 + (∑ n ∈ Icc 1 (3 * N), b x (2 * n)) +
        (∑ n ∈ Icc 1 (2 * N), b x (3 * n)) +
        (∑ n ∈ Icc 1 N, block x n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 1 + 6 * (N + 1) = (1 + 6 * N) + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring,
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    simp only [le_add_iff_nonneg_left, _root_.zero_le, sum_Icc_succ_top, ih, block]
    rw [show 6 * (N + 1) - 1 = 6 * N + 5 by omega]
    ring_nf

theorem corrected_CP {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 7) + (b x 5 - b x 6) ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤
      Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 5) - (b x 6 - b x 7) := by
  have hx0 : 0 ≤ x := by linarith
  let N := 1 + (⌊log (root x 1) / Real.log 2⌋₊ + ⌊log (root x 2) / Real.log 2⌋₊ +
    ⌊log (root x 3) / Real.log 2⌋₊ + ⌊log (root x 5) / Real.log 2⌋₊ + ⌊log (root x 7) / Real.log 2⌋₊)
  have hN : 1 ≤ N := by unfold N; omega
  have e := psi_pow_eq hx0 1 (N := 1 + 6*N) (by dsimp [N]; omega)
  have e2 := psi_pow_eq hx0 2 (N := 3*N) (by dsimp [N]; omega)
  have e3 := psi_pow_eq hx0 3 (N := 2*N) (by dsimp [N]; omega)
  have e5 := psi_pow_eq hx0 5 (N := N) (by dsimp [N]; omega)
  have e7 := psi_pow_eq hx0 7 (N := N) (by dsimp [N]; omega)
  simp only [one_mul] at e
  rw [sum_b_eq, ← e2, ← e3] at e
  have e1 : root x 1 = x := by simp [root]
  rw [e1, show b x 1 = Chebyshev.theta x by simp [b, e1]] at e
  have hUpper : (∑ n ∈ Icc 2 N, block x n) ≤ ∑ n ∈ Icc 2 N, b x (5*n) := by
    apply sum_le_sum
    intro n hn
    have hn' := (mem_Icc.mp hn).1
    unfold block
    linarith [b_antitone hx (m := 6*n) (n := 6*n+1) (by omega) (by omega),
      b_antitone hx (m := 5*n) (n := 6*n-1) (by omega) (by omega)]
  have hLower : (∑ n ∈ Icc 2 N, b x (7*n)) ≤ ∑ n ∈ Icc 2 N, block x n := by
    apply sum_le_sum
    intro n hn
    have hn' := (mem_Icc.mp hn).1
    unfold block
    linarith [b_antitone hx (m := 6*n-1) (n := 6*n) (by omega) (by omega),
      b_antitone hx (m := 6*n+1) (n := 7*n) (by omega) (by omega)]
  rw [← add_sum_Ioc_eq_sum_Icc hN] at e e5 e7
  have hsets : Ioc 1 N = Icc 2 N := by ext k; simp; omega
  simp only [hsets, mul_one] at e e5 e7
  have eB : block x 1 = b x 5 - b x 6 + b x 7 := by norm_num [block]
  rw [eB] at e
  constructor <;> linarith

#print axioms root_antitone
#print axioms b_antitone
#print axioms psi_pow_eq
#print axioms sum_b_eq
#print axioms corrected_CP

end RHFrontier.PNT.FirstBlock

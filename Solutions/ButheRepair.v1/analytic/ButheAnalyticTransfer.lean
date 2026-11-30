/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! A signed analytic replacement for the invalid all-real Büthe theta input.
This module proves mathematical transfer only. Its numerical psi premises are
explicit; it does not claim source-first re-verification of high-range zero sums. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace ButheRepair.Analytic

noncomputable def root (x : ℝ) (k : ℕ) : ℝ := x ^ ((k : ℝ)⁻¹)

theorem root_antitone {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    root x n ≤ root x m := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact inv_anti₀ hm' (by exact_mod_cast hmn)

theorem root_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ root x k :=
  Real.rpow_nonneg hx _

theorem root_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≠ 0) : (root x k) ^ k = x :=
  Real.rpow_inv_natCast_pow hx hk

theorem lt_root_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y < root x k ↔ y^k < x := by
  have hr := Real.rpow_lt_rpow_iff (z := (k : ℝ)) hy (root_nonneg hx k) (by exact_mod_cast hk)
  simpa only [rpow_natCast, root_pow hx hk.ne'] using hr.symm

theorem root_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    root x k < y ↔ x < y^k := by
  have hr := Real.rpow_lt_rpow_iff (z := (k : ℝ)) (root_nonneg hx k) hy (by exact_mod_cast hk)
  simpa only [rpow_natCast, root_pow hx hk.ne'] using hr.symm

theorem le_root_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y ≤ root x k ↔ y^k ≤ x := by
  simpa only [not_lt] using (not_congr (root_lt_iff hx hy hk))

theorem root_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    root x k ≤ y ↔ x ≤ y^k := by
  simpa only [not_lt] using (not_congr (lt_root_iff hx hy hk))

theorem root_mono {a z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z) (k : ℕ) :
    root a k ≤ root z k :=
  Real.rpow_le_rpow ha haz (by positivity)

theorem root_two (x : ℝ) : root x 2 = √x := by
  rw [Real.sqrt_eq_rpow, root]
  norm_num

theorem pow_root_reindex {x : ℝ} (hx : 0 ≤ x) {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    (root x (k*d))^d = root x k := by
  rw [root, root, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1
  push_cast
  field_simp

theorem sqrt_root {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    √(root x k) = root x (k*2) := by
  rw [← pow_root_reindex hx hk (show 0 < (2 : ℕ) by decide), Real.sqrt_sq (root_nonneg hx _)]

theorem root_ratio_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) {k : ℕ} (hk : 2 ≤ k)
    (h : q^(2*k) ≤ x) :
    root x k ≤ (q^(k-2))⁻¹ * √x := by
  let y := root x (2*k)
  have hy : 0 ≤ y := root_nonneg hx _
  have hyq : q ≤ y := (le_root_iff hx hq.le (by omega)).mpr h
  have hpow := pow_le_pow_left₀ hq.le hyq (k-2)
  have hx1 : y^2 = root x k := by
    dsimp [y]
    rw [Nat.mul_comm 2 k]
    exact pow_root_reindex hx (by omega) (by decide)
  have hx2 : y^k = √x := (pow_root_reindex hx (by decide : 0 < (2 : ℕ)) (by omega)).trans (root_two x)
  have hp : q^(k-2) * root x k ≤ √x := calc
    _ ≤ y^(k-2) * y^2 := by rw [← hx1]; gcongr
    _ = _ := by rw [← pow_add, show k-2+2=k by omega, hx2]
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (pow_pos hq _)).mpr (by simpa [mul_comm] using hp)


/-- Published asymmetric direct-sieve input, isolated from all theta conclusions. -/
def FinitePsiBand : Prop :=
  ∀ x : ℝ, 100 ≤ x → x ≤ 5 * (10 : ℝ)^10 →
    -(4 / 5 : ℝ) * sqrt x ≤ x - Chebyshev.psi x ∧
      x - Chebyshev.psi x ≤ (81 / 100 : ℝ) * sqrt x

/-- Separate published global psi input. The high-range computation remains explicit. -/
def GlobalPsiBand : Prop :=
  ∀ x : ℝ, 11 < x → x ≤ (10 : ℝ)^19 →
    |x - Chebyshev.psi x| ≤ (47 / 50 : ℝ) * sqrt x

noncomputable def signedUpper (x : ℝ) : ℝ :=
  (181 / 100 : ℝ) * sqrt x + root x 3 + root x 5 +
    (4 / 5 : ℝ) * (root x 4 + root x 6) + (47 / 50 : ℝ) * root x 10

noncomputable def signedLower (x : ℝ) : ℝ :=
  (1 / 5 : ℝ) * sqrt x - (81 / 100 : ℝ) * root x 4

/-- All child-root domains needed by the Costa-Pereira transfer. -/
theorem child_domains {x : ℝ} (hx : (10 : ℝ)^7 ≤ x)
    (hX : x ≤ 5 * (10 : ℝ)^10) :
    100 ≤ root x 3 ∧ root x 2 ≤ 5 * (10 : ℝ)^10 ∧
      11 < root x 5 ∧ root x 5 ≤ (10 : ℝ)^19 := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (le_root_iff hx0 (by norm_num) (by decide)).mpr
    norm_num at hx ⊢
    linarith only [hx]
  · apply (root_le_iff hx0 (by positivity) (by decide)).mpr
    norm_num at hX ⊢
    linarith only [hX]
  · apply (lt_root_iff hx0 (by norm_num) (by decide)).mpr
    norm_num at hx ⊢
    linarith only [hx]
  · apply (root_le_iff hx0 (by positivity) (by decide)).mpr
    norm_num at hX ⊢
    linarith only [hX]

/-- Signed all-real transfer, preserving every positive prime-power term. -/
theorem signed_transfer (finite : FinitePsiBand) (global : GlobalPsiBand)
    {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ 5 * (10 : ℝ)^10) :
    signedLower x ≤ x - Chebyshev.theta x ∧
      x - Chebyshev.theta x ≤ signedUpper x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have hx1 : 1 ≤ x := by norm_num at hx; linarith only [hx]
  obtain ⟨lo3, hi2, lo5, hi5⟩ := child_domains hx hX
  have h32 := root_antitone hx1 (m := 2) (n := 3) (by decide) (by decide)
  have f0 := finite x (by norm_num at hx; linarith only [hx]) hX
  have f2 := finite (root x 2) (lo3.trans h32) hi2
  have f3 := finite (root x 3) lo3 (h32.trans hi2)
  have f5 := abs_le.mp (global (root x 5) lo5 hi5)
  rw [sqrt_root hx0 (by decide)] at f2 f3 f5
  norm_num only [Nat.reduceMul, root_two] at f2 f3 f5
  have cpU := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have cpL := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change Chebyshev.psi x - Chebyshev.theta x ≤
    Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
      Chebyshev.psi (root x 5) at cpU
  change Chebyshev.psi (root x 2) + Chebyshev.psi (root x 3) +
    Chebyshev.psi (root x 7) ≤ Chebyshev.psi x - Chebyshev.theta x at cpL
  rw [root_two] at cpU cpL
  unfold signedLower signedUpper
  constructor <;> linarith only [f0.1, f0.2, f2.1, f2.2, f3.1, f5.1, cpL, cpU,
    Chebyshev.psi_nonneg (root x 3), Chebyshev.psi_nonneg (root x 7)]

/-- A rigorous rational summary of the stronger low analytic range.
The underlying signed/root envelope remains exported for later weighted consumers. -/
theorem finite_analytic_caps (finite : FinitePsiBand) (global : GlobalPsiBand)
    {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ 5 * (10 : ℝ)^10) :
    (4639 / 25000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
      x - Chebyshev.theta x ≤ (1905591 / 1000000 : ℝ) * sqrt x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have h3 := root_ratio_le hx0 (q := 1467 / 100) (by norm_num) (k := 3) (by decide)
    ((show (1467 / 100 : ℝ)^(2 * 3) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h4 := root_ratio_le hx0 (q := 749 / 100) (by norm_num) (k := 4) (by decide)
    ((show (749 / 100 : ℝ)^(2 * 4) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h5 := root_ratio_le hx0 (q := 501 / 100) (by norm_num) (k := 5) (by decide)
    ((show (501 / 100 : ℝ)^(2 * 5) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h6 := root_ratio_le hx0 (q := 383 / 100) (by norm_num) (k := 6) (by decide)
    ((show (383 / 100 : ℝ)^(2 * 6) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h10 := root_ratio_le hx0 (q := 1119 / 500) (by norm_num) (k := 10) (by decide)
    ((show (1119 / 500 : ℝ)^(2 * 10) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  norm_num at h3 h4 h5 h6 h10
  obtain ⟨lo, hi⟩ := signed_transfer finite global hx hX
  unfold signedLower at lo
  unfold signedUpper at hi
  constructor <;> linarith only [lo, hi, h3, h4, h5, h6, h10, sqrt_nonneg x]

#print axioms signed_transfer
#print axioms finite_analytic_caps
end ButheRepair.Analytic

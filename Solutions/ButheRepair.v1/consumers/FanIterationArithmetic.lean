/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanPomeranceRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace ButheRepair.FanPomerance.Iteration
open Real

theorem cube_condition_of_power {q r k : Nat} (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hk : 3 ≤ k) (hpow : (r : ℝ)^k ≤ (q : ℝ)^(k+1)) :
    r^3 ≤ q^4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hlogs := Real.log_le_log (pow_pos hr0 k) hpow
  rw [Real.log_pow, Real.log_pow] at hlogs
  push_cast at hlogs
  have hm : Real.log (q : ℝ) ≤ Real.log r := Real.log_le_log hq0 (by exact_mod_cast hqr)
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hm)
  have hlogcube : Real.log ((r : ℝ)^3) ≤ Real.log ((q : ℝ)^4) := by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    nlinarith
  have hnum := (Real.log_le_log_iff (pow_pos hr0 3) (pow_pos hq0 4)).mp hlogcube
  exact_mod_cast hnum

theorem child_domain {x y R : ℝ} {k p : Nat} (hk : 3 ≤ k) (hy : 241 ≤ y)
    (hx : x ≤ y^(k+1)) (hR : R^k = x) (hp : p.Prime)
    (hyp : y < (p : ℝ)) (hpR : (p : ℝ) ≤ R) :
    (p : ℝ)^2 ≤ x/p ∧ x/p < (p : ℝ)^k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp3k : (p : ℝ)^3 ≤ (p : ℝ)^k := pow_le_pow_right₀ hp1 hk
  have hpx : (p : ℝ)^k ≤ x := by
    rw [← hR]
    exact pow_le_pow_left₀ hp0.le hpR k
  constructor
  · apply (le_div_iff₀ hp0).mpr
    nlinarith [hp3k.trans hpx]
  · apply (div_lt_iff₀ hp0).mpr
    have hpw := pow_lt_pow_left₀ hyp (by linarith : (0 : ℝ)≤y) (by omega : k+1 ≠ 0)
    have hu := hx.trans_lt hpw
    simpa only [pow_succ] using hu

theorem base_square {R x : ℝ} {k : Nat} (hk : 3 ≤ k) (hR : 241 ≤ R) (heq : R^k = x) :
    R^2 ≤ x := by
  rw [← heq]
  exact pow_le_pow_right₀ (by linarith : (1 : ℝ)≤R) (by omega : 2 ≤ k)

theorem cutoff_exists {x y : ℝ} {k : Nat} (hk : 3 ≤ k) (hy : 241 ≤ y) (hx : y^k < x) :
    ∃ R : ℝ, y < R ∧ R^k = x ∧ R^2 ≤ x := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hx0 : (0 : ℝ) < x := (pow_pos hy0 k).trans hx
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let R := x ^ (1/(k : ℝ))
  have hR0 : 0 ≤ R := Real.rpow_nonneg hx0.le _
  have heq : R^k = x := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have hm : (1/(k : ℝ))*(k : ℝ) = 1 := by field_simp
    rw [hm, Real.rpow_one]
  have hyR : y < R := by
    by_contra hn
    have hh := pow_le_pow_left₀ hR0 (le_of_not_gt hn) k
    rw [heq] at hh
    linarith
  exact ⟨R,hyR,heq,base_square hk (hy.trans hyR.le) heq⟩

end ButheRepair.FanPomerance.Iteration

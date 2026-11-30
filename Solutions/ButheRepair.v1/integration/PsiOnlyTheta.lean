/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaFinite
import ButheHighRange

/-! A weaker sufficient theta contract removes the finite-psi computation
from the sieve repair. The retained positive cube-root contribution supplies
the signed lower bound. All numerical source inputs remain explicit. -/
namespace ButheRepair.PsiOnly
open Real Analytic
set_option maxHeartbeats 0

theorem lower_from_global (global : GlobalPsiBand) {x : ℝ}
    (hx : 12000 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    (3/50 : ℝ)*sqrt x ≤ x-Chebyshev.theta x := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have lo3 : 11 < root x 3 := by
    apply (lt_root_iff hx0 (by norm_num) (by decide)).mpr
    norm_num
    linarith only [hx]
  have hi2 : root x 2 ≤ (10 : ℝ)^19 := by
    apply (root_le_iff hx0 (by positivity) (by decide)).mpr
    norm_num at hX ⊢
    linarith only [hX]
  have h32 := root_antitone hx1 (m := 2) (n := 3) (by decide) (by decide)
  have f0 := abs_le.mp (global x (by linarith only [hx]) hX)
  have f2 := abs_le.mp (global (root x 2) (lo3.trans_le h32) hi2)
  have f3 := abs_le.mp (global (root x 3) lo3 (h32.trans hi2))
  rw [sqrt_root hx0 (by decide)] at f2 f3
  norm_num only [Nat.reduceMul,root_two] at f2 f3
  have cp := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx0
  change Chebyshev.psi (root x 2)+Chebyshev.psi (root x 3)+Chebyshev.psi (root x 7) ≤
    Chebyshev.psi x-Chebyshev.theta x at cp
  rw [root_two] at cp
  let u := root x 12
  have hu : 2 ≤ u := by
    apply (le_root_iff hx0 (by norm_num) (by decide)).mpr
    norm_num
    linarith only [hx]
  have h3 : u^4 = root x 3 :=
    pow_root_reindex hx0 (k := 3) (d := 4) (by decide) (by decide)
  have h4 : u^3 = root x 4 :=
    pow_root_reindex hx0 (k := 4) (d := 3) (by decide) (by decide)
  have h6 : u^2 = root x 6 :=
    pow_root_reindex hx0 (k := 6) (d := 2) (by decide) (by decide)
  have inner : 0 ≤ u^2-(47/50 : ℝ)*u-47/50 := by
    have prod := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ u+53/50 by linarith only [hu])
    nlinarith only [prod]
  have hp : 0 ≤ root x 3-(47/50 : ℝ)*root x 4-(47/50 : ℝ)*root x 6 := by
    rw [←h3,←h4,←h6]
    nlinarith only [mul_nonneg (sq_nonneg u) inner]
  linarith only [f0.1,f2.2,f3.2,cp,hp,Chebyshev.psi_nonneg (root x 7)]

theorem upper_from_global (global : GlobalPsiBand) {x : ℝ}
    (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x-Chebyshev.theta x ≤ (51/25 : ℝ)*sqrt x := by
  have hx0 : 0 ≤ x := by norm_num at hx; linarith only [hx]
  have hx1 : 1 ≤ x := by norm_num at hx; linarith only [hx]
  have lo5 : 11 < root x 5 := by
    apply (lt_root_iff hx0 (by norm_num) (by decide)).mpr
    norm_num at hx ⊢
    linarith only [hx]
  have hi2 : root x 2 ≤ (10 : ℝ)^19 := by
    apply (root_le_iff hx0 (by positivity) (by decide)).mpr
    norm_num at hX ⊢
    linarith only [hX]
  have h32 := root_antitone hx1 (m := 2) (n := 3) (by decide) (by decide)
  have h52 := root_antitone hx1 (m := 2) (n := 5) (by decide) (by decide)
  have h53 := root_antitone hx1 (m := 3) (n := 5) (by decide) (by decide)
  have f0 := abs_le.mp (global x (by norm_num at hx; linarith only [hx]) hX)
  have f2 := abs_le.mp (global (root x 2) (lo5.trans_le h52) hi2)
  have f3 := abs_le.mp (global (root x 3) (lo5.trans_le h53) (h32.trans hi2))
  have f5 := abs_le.mp (global (root x 5) lo5 (h52.trans hi2))
  rw [sqrt_root hx0 (by decide)] at f2 f3 f5
  norm_num only [Nat.reduceMul,root_two] at f2 f3 f5
  have cp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  change Chebyshev.psi x-Chebyshev.theta x ≤
    Chebyshev.psi (root x 2)+Chebyshev.psi (root x 3)+Chebyshev.psi (root x 5) at cp
  rw [root_two] at cp
  have h3 := root_ratio_le hx0 (q := 1467/100) (by norm_num) (k := 3) (by decide)
    ((show (1467/100 : ℝ)^(2*3) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h4 := root_ratio_le hx0 (q := 749/100) (by norm_num) (k := 4) (by decide)
    ((show (749/100 : ℝ)^(2*4) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h5 := root_ratio_le hx0 (q := 501/100) (by norm_num) (k := 5) (by decide)
    ((show (501/100 : ℝ)^(2*5) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h6 := root_ratio_le hx0 (q := 383/100) (by norm_num) (k := 6) (by decide)
    ((show (383/100 : ℝ)^(2*6) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  have h10 := root_ratio_le hx0 (q := 1119/500) (by norm_num) (k := 10) (by decide)
    ((show (1119/500 : ℝ)^(2*10) ≤ (10 : ℝ)^7 by norm_num).trans hx)
  norm_num at h3 h4 h5 h6 h10
  linarith only [f0.2,f2.1,f3.1,f5.1,cp,h3,h4,h5,h6,h10,sqrt_nonneg x]

theorem theta_le_self (globalPsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ (10 : ℝ)^19) : Chebyshev.theta x ≤ x := by
  by_cases early : x ≤ (10 : ℝ)^7
  · exact Finite.theta_le_self hx early
  · have lo := lower_from_global (global_band_of_source globalPsi)
      (by have : (10 : ℝ)^7 < x := lt_of_not_ge early; norm_num at this; linarith) hX
    linarith only [lo,sqrt_nonneg x]

theorem prime_left_strict_21 (globalPsi : Buthe.v1.theorem_2_psi)
    {q : ℕ} (hq : q.Prime) (hlo : 1000 < q) (hhi : (q : ℝ) ≤ (10 : ℝ)^19) :
    (q : ℝ)-IEANTN.primeThetaLeft q < (21/10 : ℝ)*sqrt q := by
  by_cases early : q ≤ 10000000
  · exact Finite.prime_left_strict_21 hq hlo (by norm_num; exact_mod_cast early)
  · have hqR : (10000001 : ℝ) ≤ q := by exact_mod_cast (show 10000001 ≤ q by omega)
    have prev : ((q-1 : ℕ) : ℝ) = (q : ℝ)-1 := by
      rw [Nat.cast_sub hq.one_le,Nat.cast_one]
    have left : (q : ℝ)-IEANTN.primeThetaLeft q ≤ (51/25 : ℝ)*sqrt q := by
      apply Coefficient.bound_at_open_cell_limit (a := (q : ℝ)-1) (by linarith)
      intro x hx hX
      have heq := theta_eq_left_cell hq (by simpa only [prev] using hx) hX
      simpa only [heq] using upper_from_global (global_band_of_source globalPsi)
        (by norm_num; linarith only [hx,hqR]) (hX.le.trans hhi)
    have hp : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast hq.pos)
    linarith only [left,hp]

#print axioms lower_from_global
#print axioms upper_from_global
#print axioms theta_le_self
#print axioms prime_left_strict_21
end ButheRepair.PsiOnly

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Better
import Mathlib.Topology.Order.DenselyOrdered

namespace PsiFast

noncomputable def critical : ℝ := (1423 - Chebyshev.psi (1422 : ℝ)) / Real.sqrt 1423

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prefix1422 : totals log3 label 1422 = (1392699832665, 251) := by
  decide +kernel

theorem prefix16 : totals log3 label 16 = (13488005980, 10) := by decide +kernel

theorem psi1422_upper : Chebyshev.psi (1422 : ℝ) ≤ (1392699832665+78*251)/1000000000 := by
  have H := (totals_bounds3 1422 (by decide)).2
  rw [prefix1422] at H
  simpa [S] using H

theorem critical_bounds :
    (803234/1000000 : ℝ) < critical ∧ critical ≤ (803235/1000000 : ℝ) := by
  have hp : 0 < Real.sqrt (1423 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt (1423 : ℝ)^2 = 1423 := Real.sq_sqrt (by norm_num)
  have HS : Real.sqrt (1423 : ℝ) ≤ 37722673/1000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hsq]
    norm_num
  constructor
  · rw [critical, lt_div_iff₀ hp]
    have H := mul_le_mul_of_nonneg_left HS (by norm_num : (0:ℝ) ≤ 803234/1000000)
    linarith only [H, psi1422_upper]
  · have H := (betterEndpointsOf betterResult_ok 1422 (by decide) (by decide)).2
    norm_num [cellNum] at H
    rw [critical, div_le_iff₀ hp]
    linarith only [H]

theorem strict_critical (x : ℝ) (ha : 17 ≤ x) (hb : x < 16384) :
    |Chebyshev.psi x - x| < critical * Real.sqrt x := by
  have hx : 0 ≤ x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hcp : 0 < critical := by linarith [critical_bounds.1]
  by_cases he : ⌊x⌋₊ = 1422
  · obtain ⟨hl,hr,hh⟩ := floor_cell x hx
    rw [he] at hl hr hh
    norm_num at hl hr hh
    have hψ : Chebyshev.psi (1422 : ℝ) < 1422 := by linarith [psi1422_upper]
    rw [hh, abs_of_nonpos (by linarith)]
    have HT : Real.sqrt x < Real.sqrt 1423 := Real.sqrt_lt_sqrt hx hr
    have HT' : 1 ≤ Real.sqrt x := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
    have Hc : critical < Real.sqrt (1423 : ℝ) + Real.sqrt x := by
      linarith [critical_bounds.2, Real.sqrt_nonneg (1423 : ℝ)]
    have hsquare : (Real.sqrt (1423 : ℝ) + Real.sqrt x) *
        (Real.sqrt (1423 : ℝ) - Real.sqrt x) = 1423 - x := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 1423 by norm_num), Real.sq_sqrt hx]
    have d : critical * (Real.sqrt 1423 - Real.sqrt x) < 1423 - x :=
      (mul_lt_mul_of_pos_right Hc (sub_pos.mpr HT)).trans_eq hsquare
    have hD : critical * Real.sqrt 1423 = 1423 - Chebyshev.psi (1422 : ℝ) := by
      unfold critical
      exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))
    linarith only [d,hD]
  · have H := outside_critical x ha hb he
    exact H.trans_lt (mul_lt_mul_of_pos_right (by linarith [critical_bounds.1]) hs)

theorem sharp_iff (c : ℝ) :
    (∀ x : ℝ, 17 ≤ x → x < 16384 → |Chebyshev.psi x - x| ≤ c * Real.sqrt x)
      ↔ critical ≤ c := by
  constructor
  · intro h
    let S : Set ℝ := {x | x - Chebyshev.psi (1422 : ℝ) ≤ c * Real.sqrt x}
    have hclosed : IsClosed S :=
      isClosed_le (continuous_id.sub continuous_const)
        (continuous_const.mul Real.continuous_sqrt)
    have hsub : Set.Ico (1422 : ℝ) 1423 ⊆ S := by
      rintro x ⟨ha,hb⟩
      have hx : 0 ≤ x := by linarith
      have hfloor : ⌊x⌋₊ = 1422 := Nat.floor_eq_on_Ico 1422 x ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      have hpsi : Chebyshev.psi x = Chebyshev.psi (1422 : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor x, hfloor]
        rfl
      have H := h x (by linarith) (by linarith)
      rw [hpsi] at H
      change x - Chebyshev.psi (1422 : ℝ) ≤ c * Real.sqrt x
      linarith only [(neg_le_abs (Chebyshev.psi (1422 : ℝ) - x)).trans H]
    have H : (1423 : ℝ) ∈ closure (Set.Ico (1422 : ℝ) 1423) := by
      rw [closure_Ico (by norm_num)]
      exact ⟨by norm_num, le_rfl⟩
    have hh : (1423 : ℝ) ∈ S := hclosed.closure_subset_iff.mpr hsub H
    unfold critical
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    exact hh
  · intro h x ha hb
    exact (strict_critical x ha hb).le.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

theorem fails_before_17 :
    (803235/1000000 : ℝ) * Real.sqrt (169/10) <
      |Chebyshev.psi (169/10 : ℝ) - 169/10| := by
  have HF : ⌊(169/10 : ℝ)⌋₊ = 16 := by
    apply Nat.floor_eq_on_Ico
    norm_num
  have HP : Chebyshev.psi (169/10 : ℝ) ≤ 27/2 := by
    rw [Chebyshev.psi_eq_psi_coe_floor _, HF]
    have H := (totals_bounds3 16 (by decide)).2
    rw [prefix16] at H
    norm_num [S] at H ⊢
    linarith
  have Hsqrt : Real.sqrt (169/10 : ℝ) ≤ 33/8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have Hm := mul_le_mul_of_nonneg_left Hsqrt (by norm_num : (0:ℝ) ≤ 803235/1000000)
  rw [abs_of_nonpos (by linarith)]
  linarith only [HP,Hm]

#print axioms sharp_iff
#print axioms fails_before_17
end PsiFast

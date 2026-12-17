import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace Stability
variable {ι : Type*}

theorem gains (s : Finset ι) (g : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ g i) :
    1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp := h a (mem_insert_self ..)
    have hs : ∀ i ∈ s, 0 ≤ g i := fun i hi => h i (mem_insert_of_mem hi)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) (by linarith : 0 ≤ 1 + g a))
    nlinarith [mul_nonneg hp (sum_nonneg hs)]

theorem losses (s : Finset ι) (g : ι → ℝ) (h : ∀ i ∈ s, g i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp := h a (mem_insert_self ..)
    have hs : ∀ i ∈ s, g i ∈ Set.Icc (0:ℝ) 1 := fun i hi => h i (mem_insert_of_mem hi)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hp.2))
    nlinarith [mul_nonneg hp.1 (sum_nonneg fun i hi => (hs i hi).1)]

theorem transfer {n M A D E c r b : ℝ} (p q : Finset ι) (g l : ι → ℝ)
    (hM : 0 < M) (hn : M ≤ n) (ha : 0 ≤ A) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hc : 0 < c) (crit : c ≤ A - (1+A/M)*(D+E))
    (hr : 1 - E/n ≤ r) (hb : 1 ≤ b)
    (hg : ∀ i ∈ p, 0 ≤ g i) (hl : ∀ i ∈ q, l i ∈ Set.Icc (0:ℝ) 1)
    (hA : A/n < b-1 + ∑ i ∈ p, g i) (hD : ∑ i ∈ q, l i ≤ D/n) :
    1 + c/n < (b * ∏ i ∈ p, (1+g i)) * (r * ∏ i ∈ q, (1-l i)) := by
  have np := hM.trans_le hn
  have da := div_le_div_of_nonneg_left ha hM hn
  have cp : c ≤ A - (1+A/n)*(D+E) := by
    have := mul_le_mul_of_nonneg_right (add_le_add_right da 1) (add_nonneg hd he)
    linarith
  have hmain : 1 + c/n ≤ (1+A/n)*(1-(D+E)/n) := by
    have := div_le_div_of_nonneg_right cp np.le
    rw [sub_div, mul_div_assoc] at this
    linarith
  have hp : 0 < 1-(D+E)/n := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1+A/n) h
    linarith [div_pos hc np]
  have h1 : 1+A/n < b * ∏ i ∈ p, (1+g i) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (gains p g hg) (by linarith : 0 ≤ b))
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sum_nonneg hg)]
  have h2 : 1-(D+E)/n ≤ r * ∏ i ∈ q, (1-l i) := by
    rw [add_div] at hp ⊢
    have d : 0 ≤ D/n := by positivity
    have e : 0 ≤ E/n := by positivity
    have hz : 1-D/n ≤ ∏ i ∈ q, (1-l i) := by linarith [losses q l hl]
    apply le_trans _ (mul_le_mul hr hz (by linarith) (by linarith))
    nlinarith [mul_nonneg e d]
  exact lt_of_le_of_lt hmain (lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hp)
    (mul_le_mul_of_nonneg_left h2 (by linarith [div_nonneg ha np.le])))

#print axioms transfer
end Stability

namespace Stability
private abbrev R : ℚ := 101/100
private abbrev T : ℚ := 11562
private abbrev w (i : ℕ) : ℚ := 1/(R^i*(R^i+1/T))
private abbrev score (a d e : ℚ) := a-(1+a/T^2)*(d+e)

theorem checks :
    R^6 < T ∧ w 1 > 9802/10000 ∧ w 2 > 9608/10000 ∧ w 3 > 9416/10000 ∧
    (1-1/128:ℚ)/2 ≥ 496/1000 ∧ (1-1/64:ℚ)/2 ≥ 492/1000 ∧
    128*4096*R^16/T^2 < 47/10000 ∧ 64*2^28*R^30/T^3 < 151/10000 ∧
    score (496/1000+3*(9802/10000)+9608/10000) (4*R) (47/10000) > 35/100 ∧
    score (496/1000+4*(9802/10000)) (3*R+R^2) (47/10000) > 35/100 ∧
    score (492/1000+5*(9416/10000)) (5*R^2) (151/10000) > 8/100 ∧
    score (492/1000+5*(9608/10000)) (5*R^3) (151/10000) > 8/100 ∧
    (4096/7:ℚ)-2^6-36 ≥ 485 ∧
    (2^28/23:ℚ)-2^22-54*((2^28+11561:ℕ)/11562 : ℕ) > 6000000 := by
  norm_num [score, w, T, R]
#print axioms checks
end Stability

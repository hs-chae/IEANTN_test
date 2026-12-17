import Mathlib

open Finset

-- Products controlling normalized divisor sums.
theorem prod_bonus {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h : 0 ≤ ∑ i ∈ s, f i := sum_nonneg (fun i _ => hf i)
    nlinarith [mul_nonneg (hf a) h, mul_le_mul_of_nonneg_left ih (hf a)]

theorem prod_cost {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h : 0 ≤ ∑ i ∈ s, f i := sum_nonneg (fun i _ => hf i)
    nlinarith [mul_nonneg (hf a) h,
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hu a))]

theorem gain {ι κ : Type*} (p : Finset ι) (q : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (A B d n r : ℝ)
    (hn : 0 < n) (ha : 0 ≤ A) (hd : 0 ≤ d) (hdn : d < n)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, g i ≤ 1)
    (hp : A/n ≤ ∑ i ∈ p, f i) (hq : ∑ i ∈ q, g i < B/n)
    (hr : (∏ i ∈ p, (1 + f i)) *
      ((1 - d/n) * ∏ i ∈ q, (1 - g i)) ≤ r) :
    1 + (A - B - d - A*(B+d)/n)/n < r := by
  have h1 : 1+A/n ≤ ∏ i ∈ p, (1+f i) :=
    (add_le_add_right hp 1).trans (prod_bonus p f hf)
  have ht : 0 < 1-d/n := sub_pos.mpr ((div_lt_one hn).mpr hdn)
  have h2 : 1-(B+d)/n < (1-d/n) * ∏ i ∈ q, (1-g i) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (prod_cost q g hg hu) ht.le)
    rw [add_div]
    have hsum : 0 ≤ ∑ i ∈ q, g i := sum_nonneg (fun i _ => hg i)
    nlinarith [mul_nonneg (div_nonneg hd hn.le) hsum]
  have h3 := mul_lt_mul_of_pos_left h2 (show 0 < 1+A/n by positivity)
  have h4 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg ht.le (prod_nonneg (s := q) (f := fun i => 1-g i)
      (fun i _ => sub_nonneg.mpr (hu i))))
  have he : 1 + (A - B - d - A*(B+d)/n)/n = (1+A/n)*(1-(B+d)/n) := by
    field_simp
    ring
  rw [he]
  exact h3.trans_le (h4.trans hr)

#print axioms gain

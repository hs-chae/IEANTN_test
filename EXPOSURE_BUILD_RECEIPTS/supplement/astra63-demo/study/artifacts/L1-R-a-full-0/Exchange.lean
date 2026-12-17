import Mathlib

private theorem constProd {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℝ)
    (ha : 0 ≤ a) (h : ∀ i ∈ s, a ≤ f i) : a ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    have h1 := h i (by simp)
    exact mul_le_mul h1 (ih (fun j hj => h j (by simp [hj])))
      (by positivity) (ha.trans h1)

/-- Two families of local factors, such as normalized divisor-sum ratios,
with individual lower bounds; no disjointness needed in this lemma. -/
theorem transfer {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (a b r c : ℝ)
    (hf : ∀ i ∈ P, 1 + a ≤ f i)
    (hg : ∀ j ∈ Q, 1 - b ≤ g j)
    (ha : 0 ≤ a) (hb' : b ≤ 1)
    (hs : 0 ≤ 1 - Q.card * b) (hr : 0 ≤ r)
    (test : c < r * (1 + P.card * a) * (1 - Q.card * b)) :
    c < r * (∏ i ∈ P, f i) * (∏ j ∈ Q, g j) := by
  have A : 1 + P.card * a ≤ ∏ i ∈ P, f i := by
    refine (one_add_mul_le_pow (by linarith : -2 ≤ a) P.card).trans ?_
    exact constProd P _ f (by linarith) hf
  have B : 1 - Q.card * b ≤ ∏ j ∈ Q, g j := by
    rw [sub_eq_add_neg, ← mul_neg]
    refine (one_add_mul_le_pow (by linarith : -2 ≤ -b) Q.card).trans ?_
    rw [← sub_eq_add_neg]
    exact constProd Q _ g (by linarith) hg
  exact test.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left A hr)
    B hs (mul_nonneg hr (le_trans (by positivity) A)))

theorem gain {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (t : ℕ) (u : ℝ)
    (hp : P.card = 5*t) (hq : Q.card = 3*t)
    (ht : 10 ≤ t) (hu : 0 < u) (h : t*u ≤ 1/40000)
    (hf : ∀ i ∈ P, 1 + 0.825*u ≤ f i)
    (hg : ∀ j ∈ Q, 1 - 1.07*u ≤ g j) :
    1 + 0.9*(t*u) <
      (1 - u/10) * (∏ i ∈ P, f i) * (∏ j ∈ Q, g j) := by
  have ht' : (10 : ℝ) ≤ t := by exact_mod_cast ht
  have H := mul_le_mul_of_nonneg_right ht' hu.le
  apply transfer P Q f g (0.825*u) (1.07*u) _ _ hf hg
  · positivity
  · linarith
  · rw [hq]; push_cast; linarith
  · linarith
  · rw [hp, hq]; push_cast
    have hu' : u/10 ≤ (t*u)/100 := by linarith
    calc
      _ < (1 - (t*u)/100) * (1 + (5:ℝ)*t*(0.825*u)) *
          (1 - (3:ℝ)*t*(1.07*u)) := by
        have hz : 0 < (t:ℝ)*u := by linarith
        have aux : 0 < (t*u)*(0.005 - 14*(t*u)) :=
          mul_pos hz (by linarith)
        have cube := pow_pos hz 3
        have sq := sq_nonneg ((t:ℝ)*u)
        linarith only [aux, cube, sq]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)

#print axioms transfer
#print axioms gain

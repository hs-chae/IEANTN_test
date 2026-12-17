import Mathlib

-- A general product transfer with arbitrary local gains and losses.
theorem gain {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := hf i (by simp)
    have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (by simp [hj])
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hp := Finset.sum_nonneg hs
    nlinarith [mul_nonneg h hp, mul_le_mul_of_nonneg_left (ih hs)
      (show 0 ≤ 1 + f i by linarith)]

theorem loss {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    1 - ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨h,k⟩ := hg i (by simp)
    have hs : ∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1 :=
      fun j hj => hg j (by simp [hj])
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hp := Finset.sum_nonneg (s := s) (f := g) fun j hj => (hs j hj).1
    nlinarith [mul_nonneg h hp, mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr k)]

theorem transfer {ι : Type*} (s t : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ t, 0 ≤ g i ∧ g i ≤ 1)
    (u A B : ℝ) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (ha : A ≤ ∑ i ∈ s, f i) (hb : ∑ i ∈ t, g i ≤ B) (hB : B ≤ 1) :
    u * (1 + A) * (1 - B) ≤
      u * (∏ i ∈ s, (1 + f i)) * (∏ i ∈ t, (1 - g i)) := by
  have H := (add_le_add_right ha 1).trans (gain s f hf)
  exact mul_le_mul (mul_le_mul_of_nonneg_left H hu)
    ((sub_le_sub_left hb 1).trans (loss t g hg)) (sub_nonneg.mpr hB)
    (mul_nonneg hu (le_trans (by linarith) H))

-- Scalable numerical criterion.
set_option maxHeartbeats 800000 in
theorem margin (x h : ℝ) (hx : 11562 ≤ x) (hh : 3 ≤ h) (hs : h ≤ x) :
    1 + 3*h/x^2 <
    (1 - (1/4)/x^2) * (1 + (12*h/(1.06*(1.06+1/x)))/x^2) *
    (1 - 7*h*1.06/x^2) := by
  have xp : 0 < x := by linarith
  have hp : 0 < h := by linarith
  have inv : 1/x ≤ 1/11562 := by rw [div_le_div_iff₀] <;> linarith
  have ha : 10.6*h ≤ 12*h/(1.06*(1.06+1/x)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left inv hp.le]
  have hb : 0 ≤ 1 - 7*h*1.06/x^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have he : 0 ≤ 1 - (1/4)/x^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have H : 1 - (7.42*h+1/4)/x^2 ≤
      (1 - (1/4)/x^2) * (1 - 7*h*1.06/x^2) := by
    field_simp
    linarith
  calc
    _ < (1 + 10.6*h/x^2) * (1 - (7.42*h+1/4)/x^2) := by
      field_simp
      have K : 11562*h ≤ x^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x),
        mul_le_mul_of_nonneg_left K hp.le, K, hp]
    _ ≤ _ := by
      rw [mul_right_comm (1 - (1/4)/x^2)]
      rw [mul_comm (1 + 10.6*h/x^2)]
      exact mul_le_mul H (by gcongr) (by positivity) (mul_nonneg he hb)

#print axioms transfer
#print axioms margin

import Mathlib

open Finset
namespace Stability
variable {ι : Type*}

theorem gain (A : Finset ι) (g : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i ∈ A, 1 + c ≤ g i) :
    1 + A.card * c ≤ ∏ i ∈ A, g i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h := ih fun i hi => hg i (mem_insert_of_mem hi)
    have k := hg a (mem_insert_self a A)
    calc
      _ ≤ (1 + c) * (1 + (A.card : ℝ) * c) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sq_nonneg c)]
      _ ≤ _ := mul_le_mul k h (by positivity) (by linarith)

theorem loss (A : Finset ι) (g : ι → ℝ) (c : ℝ)
    (hc' : c ≤ 1) (hg : ∀ i ∈ A, 1 - c ≤ g i) :
    1 - A.card * c ≤ ∏ i ∈ A, g i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h := ih fun i hi => hg i (mem_insert_of_mem hi)
    have k := hg a (mem_insert_self a A)
    have hp : 0 ≤ ∏ i ∈ A, g i :=
      prod_nonneg fun i hi => by linarith [hg i (mem_insert_of_mem hi)]
    calc
      _ ≤ (1 - c) * (1 - (A.card : ℝ) * c) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sq_nonneg c)]
      _ ≤ (1 - c) * ∏ i ∈ A, g i := mul_le_mul_of_nonneg_left h (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right k hp

-- u = 1/n.  The hypotheses concern the individual local ratios.
theorem transfer (A D : Finset ι) (g : ι → ℝ) (h : ℕ) (u : ℝ)
    (hu : 0 < u) (hh : 8 ≤ h) (small : h * u ≤ 1/10000)
    (ha : A.card = 10*h) (hd : D.card = 6*h)
    (up : ∀ i ∈ A, 1 + 0.75*u ≤ g i)
    (down : ∀ i ∈ D, 1 - 1.08*u ≤ g i) :
    1 + 0.8*h*u < (∏ i ∈ A, g i) * ((1-u) * ∏ i ∈ D, g i) := by
  have eh : (8 : ℝ) ≤ h := by exact_mod_cast hh
  have eu : 8*u ≤ h*u := mul_le_mul_of_nonneg_right eh hu.le
  have a := gain A g _ (by positivity : 0 ≤ 0.75*u) up
  have d := loss D g (1.08*u) (by linarith) down
  rw [ha] at a
  rw [hd] at d
  push_cast at a d
  have b : 1-(6.48*h*u+u) ≤ (1-u) * ∏ i ∈ D, g i := by
    have aux := mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ 1-u)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg u)]
  calc
    _ < (1+10*(h : ℝ)*(0.75*u)) * (1-(6.48*h*u+u)) := by
      have t := mul_le_mul_of_nonneg_left
        (show 6.48*h*u+u ≤ 0.001 by linarith) (show 0 ≤ h*u by positivity)
      linarith
    _ ≤ _ := mul_le_mul a b (by linarith) (by linarith)

#print axioms transfer
end Stability

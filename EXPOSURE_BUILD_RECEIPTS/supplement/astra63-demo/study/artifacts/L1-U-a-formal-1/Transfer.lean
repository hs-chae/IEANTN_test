import Mathlib
open Finset
namespace Stability

theorem linear_product {ι : Type*} (A : Finset ι) (f : ι → ℝ) (a : ℝ)
    (ha : -1 ≤ a) (hf : ∀ i ∈ A, 1 + a ≤ f i) :
    1 + A.card * a ≤ ∏ i ∈ A, f i := by
  refine (one_add_mul_le_pow (by linarith : -2 ≤ a) A.card).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by linarith) hf

theorem transfer {ι : Type*} (A B : Finset ι) (f g : ι → ℝ)
    (a b d u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : B.card * b + d ≤ 1) (hsmall : b ≤ 1)
    (hf : ∀ i ∈ A, 1 + a ≤ f i) (hg : ∀ i ∈ B, 1 - b ≤ g i)
    (hu : 1 - d ≤ u) :
    (1 + A.card * a) * (1 - (B.card * b + d)) ≤
      (∏ i ∈ A, f i) * ((∏ i ∈ B, g i) * u) := by
  have af := linear_product A f a (by linarith) hf
  have bg := linear_product B g (-b) (by linarith) (by simpa [sub_eq_add_neg] using hg)
  have h0 : 0 ≤ (B.card : ℝ) * b := by positivity
  have h1 : 0 ≤ 1 + (A.card : ℝ) * a := by positivity
  apply mul_le_mul af _ (by linarith) (h1.trans af)
  calc
    _ ≤ (1 + B.card * (-b)) * (1 - d) := by nlinarith [mul_nonneg h0 hd]
    _ ≤ _ := mul_le_mul bg hu (by linarith) (by linarith)

theorem benchmark (A B : Finset ℝ) (n u : ℝ)
    (hn : 99000000 ≤ n) (hr : A.card = 116) (hk : B.card = 62)
    (hp : ∀ p ∈ A, 0 < p ∧ p^2 ≤ 1.44*n)
    (hq : ∀ q ∈ B, n ≤ 1.12*q)
    (hu : 1 - 1/(4*n) ≤ u) :
    1 + 10/n <
      (∏ p ∈ A, (1 + 1/(p*(p+1)))) * ((∏ q ∈ B, q/(q+1)) * u) := by
  have n0 : 0 < n := by linarith
  refine lt_of_lt_of_le ?_ (transfer A B (fun p => 1 + 1/(p*(p+1)))
    (fun q => q/(q+1)) (0.694/n) (1.12/n) (1/(4*n)) u
    (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ hu)
  · rw [hr,hk]
    norm_num
    field_simp
    linarith
  · rw [hk]
    norm_num
    field_simp
    linarith
  · field_simp
    linarith
  · intro p h
    obtain ⟨p0, ps⟩ := hp p h
    have pm : p ≤ 0.0005*n := by nlinarith [sq_nonneg (p - 2000)]
    apply add_le_add le_rfl
    field_simp
    linarith
  · intro q h
    have qe := hq q h
    have q0 : 0 < q := by linarith
    field_simp
    linarith

#print axioms Stability.transfer
#print axioms Stability.benchmark
end Stability

import Mathlib
open Real Finset

theorem log_floor {w : ℝ} (hw : 0 < w) : 1 - 1/w ≤ log w := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hw)
  rw [log_inv] at h
  rw [one_div]
  linarith

/-- u represents p²+p and v represents r. w is retained size fraction. -/
theorem exchange {ι : Type} (P Q : Finset ι) (u v : ι → ℝ)
    {w g l : ℝ} (hw : 0 < w)
    (hu : ∀ i ∈ P, 0 < u i) (hv : ∀ i ∈ Q, 0 < v i)
    (hg : ∀ i ∈ P, g ≤ 1 / (u i + 1))
    (hl : ∀ i ∈ Q, 1 / v i ≤ l)
    {c : ℝ} (hc : 0 < c)
    (budget : c ≤ 1 - 1/w + P.card*g - Q.card*l) :
    1 + c < w * (∏ i ∈ P, (1 + 1 / u i)) / (∏ i ∈ Q, (1 + 1 / v i)) := by
  have a : ∀ i ∈ P, 0 < 1 + 1 / u i := by
    intro i hi
    have := hu i hi
    positivity
  have b : ∀ i ∈ Q, 0 < 1 + 1 / v i := by
    intro i hi
    have := hv i hi
    positivity
  have A := prod_pos a
  have B := prod_pos b
  have lo : (P.card : ℝ)*g ≤ ∑ i ∈ P, log (1 + 1/u i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    apply (hg i hi).trans
    apply le_trans _ (log_floor (a i hi))
    have := hu i hi
    apply le_of_eq
    field_simp
    ring
  have up : (∑ i ∈ Q, log (1 + 1/v i)) ≤ (Q.card : ℝ)*l := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    linarith [hl i hi, log_le_sub_one_of_pos (b i hi)]
  rw [add_comm]
  refine (add_one_lt_exp hc.ne').trans_le ?_
  have pos := div_pos (mul_pos hw A) B
  apply (le_log_iff_exp_le pos).mp
  rw [log_div (mul_pos hw A).ne' B.ne', log_mul hw.ne' A.ne',
    log_prod (fun i hi => (a i hi).ne'), log_prod (fun i hi => (b i hi).ne')]
  linarith [log_floor hw]

#print axioms exchange

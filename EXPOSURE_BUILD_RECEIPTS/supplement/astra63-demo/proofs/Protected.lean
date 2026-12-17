import VariableWitness

namespace LcmDev
open ArithmeticFunction hiding log
open Finset Nat Real

/-- A positive filler, protected valuations, a strict size test and a scalar
    margin test suffice. No floor operation is required. -/
theorem Criterion.protected_transfer (c : Criterion) (t : ℕ) (ht : 0 < t)
    (S : Finset ℕ) (gain : ℝ)
    (preserve : ∀ s ∈ S, ¬s ∣ 4 * (∏ i, c.p i) * t ∧ ¬s ∣ ∏ i, c.q i)
    (size : 4 * (∏ i, c.p i) * t < ∏ i, c.q i)
    (margin : (1 + gain / c.n) * (∏ i, (1 + (1 : ℝ) / c.q i)) *
        ((∏ i, c.q i : ℕ) : ℝ) <
        ((∏ i, (1 + 1 / (c.p i * (c.p i + 1 : ℝ)))) * (1 + 3 / (8 * c.n))) *
        ((4 * (∏ i, c.p i) * t : ℕ) : ℝ)) :
    0 < c.witness t ∧ c.witness t < Nat.lcmUpto c.n ∧
    (∀ s ∈ S, (c.witness t).factorization s = (Nat.lcmUpto c.n).factorization s) ∧
    (1 + gain / c.n) * σ (Nat.lcmUpto c.n) < (σ (c.witness t) : ℝ) := by
  change 0 < c.witness t ∧ c.witness t < L c.n ∧
    (∀ s ∈ S, (c.witness t).factorization s = (L c.n).factorization s) ∧
    (1 + gain / c.n) * σ (L c.n) < (σ (c.witness t) : ℝ)
  have wp := c.witness_pos t ht
  have lp := c.L_pos
  have lpp := c.L'_pos
  have pq : 0 < ∏ i, c.q i := prod_pos fun i _ ↦ (c.hq i).pos
  have pp : 0 < ∏ i, c.p i := prod_pos fun i _ ↦ (c.hp i).pos
  refine ⟨wp, ?_, ?_, ?_⟩
  · rw [c.L_eq_prod_q_mul_L', witness]
    exact Nat.mul_lt_mul_of_pos_right size lpp
  · intro s hs
    obtain ⟨h1,h2⟩ := preserve s hs
    rw [c.L_eq_prod_q_mul_L', witness, Nat.factorization_mul (by positivity) lpp.ne',
        Nat.factorization_mul pq.ne' lpp.ne']
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h1,
      Nat.factorization_eq_zero_of_not_dvd h2]
  · have hpos : 0 < σnorm c.L' :=
      div_pos (cast_pos.mpr (by rw [σ, sigma_pos_iff]; exact lpp)) (by positivity)
    have recon (m : ℕ) (h : 0 < m) : (σ m : ℝ) = σnorm m * m :=
      (div_mul_cancel₀ _ (show (m : ℝ) ≠ 0 by positivity)).symm
    rw [recon _ lp, recon _ wp, c.σnorm_ln_eq]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
      (c.σnorm_witness_ge_σnorm_L'_mul t ht) (by positivity))
    have z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left margin hpos)
      (show (0 : ℝ) < c.L' by positivity)
    rw [c.L_eq_prod_q_mul_L', witness, cast_mul, cast_mul]
    convert z using 1 <;> ring

theorem Criterion.distinct_fillers (c : Criterion) : Function.Injective c.witness := by
  intro s t h
  have hp : 0 < ∏ i, c.p i := prod_pos fun i _ ↦ (c.hp i).pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4 * ∏ i, c.p i)
    (Nat.eq_of_mul_eq_mul_right c.L'_pos h)

#print axioms LcmDev.Criterion.protected_transfer
#print axioms LcmDev.Criterion.distinct_fillers
end LcmDev

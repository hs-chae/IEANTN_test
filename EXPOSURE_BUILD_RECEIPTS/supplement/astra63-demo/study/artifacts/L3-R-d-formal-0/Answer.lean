import CoreLcm

/- Quantitative and valuation-preserving extension of the LcmDev construction.
   The ratio comparison uses the reciprocal step in LcmDev.lean (Lcm.v2),
   Criterion.not_highlyAbundant_1; here we retain a weight throughout. -/
namespace LcmDev.Criterion
open ArithmeticFunction

lemma unchanged (c : Criterion) (s : ℕ) (hs : Nat.Prime s) (hs2 : s ≠ 2)
    (hsp : ¬s ∣ ∏ i, c.p i) (hsq : ¬s ∣ ∏ i, c.q i) (hsm : ¬s ∣ c.m) :
    c.M.factorization s = (L c.n).factorization s := by
  have hs4 : ¬s ∣ 4 := by
    intro hd
    have hd' : s ∣ 2 ^ 2 := hd
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow hd'))
  have hsu : ¬s ∣ (4 * ∏ i, c.p i) * c.m := by
    simp only [hs.dvd_mul, hs4, hsp, hsm, or_self, not_false_eq_true]
  have hu : 0 < (4 * ∏ i, c.p i) * c.m :=
    mul_pos (mul_pos (by decide) (Finset.prod_pos fun i _ => (c.hp i).pos)) c.m_pos
  have hv : 0 < ∏ i, c.q i := Finset.prod_pos fun i _ => (c.hq i).pos
  rw [M, c.L_eq_prod_q_mul_L', Nat.factorization_mul hu.ne' c.L'_pos.ne',
    Nat.factorization_mul hv.ne' c.L'_pos.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hsu, Nat.factorization_eq_zero_of_not_dvd hsq]

lemma weighted (c : Criterion) (A : ℝ)
    (h : A * (∏ i, (1 + (1 : ℝ) / c.q i)) ≤
      (∏ i, (1 + (1 : ℝ) / (c.p i * (c.p i + 1)))) * (1 + (3 : ℝ) / (8 * c.n)) *
        (1 - 4 * (∏ i, (c.p i : ℝ)) / ∏ i, (c.q i : ℝ))) :
    A * (σ (L c.n) : ℝ) < (σ c.M : ℝ) := by
  let R : ℝ := 1 - 4 * (∏ i, (c.p i : ℝ)) / ∏ i, (c.q i : ℝ)
  have hM : (0 : ℝ) < c.M := Nat.cast_pos.mpr c.M_pos
  have hL : (0 : ℝ) < L c.n := Nat.cast_pos.mpr c.L_pos
  have hR : 0 < R := by
    unfold R
    rw [sub_pos, div_lt_one (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (c.hq i).pos)]
    exact_mod_cast c.prod_p_le_prod_q
  have hsize : R < c.M / (L c.n : ℝ) := by
    have hinv : (L c.n : ℝ) / c.M < R⁻¹ := by
      simpa only [R, Nat.cast_prod] using c.Ln_div_M_lt
    rwa [lt_inv_comm₀ (div_pos hL hM) hR, inv_div] at hinv
  have hbase : 0 ≤ σnorm c.L' := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpos : 0 < σnorm c.M :=
    div_pos (Nat.cast_pos.mpr (sigma_pos_iff.mpr c.M_pos)) hM
  apply (div_lt_div_iff_of_pos_right hL).mp
  calc
    A * (σ (L c.n) : ℝ) / L c.n = A * σnorm (L c.n) := mul_div_assoc _ _ _
    _ = σnorm c.L' * (A * ∏ i, (1 + (1 : ℝ) / c.q i)) := by
      rw [c.σnorm_ln_eq, mul_left_comm]
    _ ≤ σnorm c.L' * ((∏ i, (1 + (1 : ℝ) / (c.p i * (c.p i + 1)))) *
        (1 + (3 : ℝ) / (8 * c.n)) * R) := mul_le_mul_of_nonneg_left h hbase
    _ ≤ σnorm c.M * R := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right c.σnorm_M_ge_σnorm_L'_mul hR.le
    _ < σnorm c.M * (c.M / (L c.n : ℝ)) := mul_lt_mul_of_pos_left hsize hpos
    _ = (σ c.M : ℝ) / L c.n := by
      rw [← mul_div_assoc, σnorm, div_mul_cancel₀ _ hM.ne']

end LcmDev.Criterion

open ArithmeticFunction
open scoped BigOperators
theorem deliver (n : ℕ) (hn : 1 ≤ n) (p q : Fin 3 → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hq : ∀ i, Nat.Prime (q i))
    (mp : StrictMono p) (mq : StrictMono q)
    (h1 : Real.sqrt (n : ℝ) < p 0) (h2 : p 2 < q 0) (h3 : q 2 < n)
    (g : ℝ) (hg : 0 < g)
    (h : (1 + g / n) * (∏ i, (1 + (1 : ℝ) / q i)) ≤
      (∏ i, (1 + (1 : ℝ) / (p i * (p i + 1)))) * (1 + (3 : ℝ) / (8 * n)) *
        (1 - 4 * (∏ i, (p i : ℝ)) / ∏ i, (q i : ℝ)))
    (S : Finset ℕ)
    (fixed : ∀ s ∈ S, Nat.Prime s ∧ s ≠ 2 ∧ ¬s ∣ (∏ i, p i) ∧
      ¬s ∣ (∏ i, q i) ∧ ¬s ∣ (∏ i, q i) / (4 * ∏ i, p i)) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (∀ s ∈ S, m.factorization s = (Nat.lcmUpto n).factorization s) ∧
      (1 + g / n) * (sigma 1 (Nat.lcmUpto n) : ℝ) < (sigma 1 m : ℝ) := by
  have hA : (1 : ℝ) ≤ 1 + g / n := le_add_of_nonneg_right (by positivity)
  have hQ : 0 ≤ ∏ i, (1 + (1 : ℝ) / q i) := Finset.prod_nonneg fun i _ => by positivity
  let c : LcmDev.Criterion :=
    ⟨n, hn, p, hp, mp, q, hq, mq, h1, h2, h3, (le_mul_of_one_le_left hQ hA).trans h⟩
  refine ⟨c.M, c.M_pos, c.M_lt, ?_, c.weighted (1 + g / n) h⟩
  intro s hs
  obtain ⟨pr, ne, sp, sq, sm⟩ := fixed s hs
  exact c.unchanged s pr ne sp sq sm

#print axioms deliver

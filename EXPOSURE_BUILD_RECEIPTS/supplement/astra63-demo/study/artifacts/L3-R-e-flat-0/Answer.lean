/-
Quantitative and valuation-preserving variant. The comparison below
adapts parts of Criterion.not_highlyAbundant_{1,2} from
/network/Solutions/Lcm.v2/LcmDev.lean (Terence Tao, copyright (c) 2026
IEANTN contributors, Apache 2.0; see LICENSE and Criterion.lean).
-/
import Criterion

namespace LcmDev
open ArithmeticFunction Finset Nat

/-- Preserve a real multiplier through the normalized comparison.
Strictness comes from the size of the remainder. -/
lemma Criterion.gain (c : Criterion) (a : ℝ)
    (h : a * (∏ i, (1 + (1 : ℝ) / c.q i)) ≤
      (∏ i, (1 + (1 : ℝ) / (c.p i * (c.p i + 1)))) * (1 + (3 : ℝ) / (8 * c.n)) *
        (1 - 4 * (∏ i, (c.p i : ℝ)) / ∏ i, (c.q i : ℝ))) :
    a * (σ (L c.n) : ℝ) < (σ c.M : ℝ) := by
  have hM : (0 : ℝ) < c.M := cast_pos.mpr c.M_pos
  have hL : (0 : ℝ) < L c.n := cast_pos.mpr c.L_pos
  have hσM : 0 < σnorm c.M := by
    exact div_pos (cast_pos.mpr <| by rw [σ, sigma_pos_iff]; exact c.M_pos) hM
  let R := 1 - 4 * (∏ i, (c.p i : ℝ)) / ∏ i, (c.q i : ℝ)
  have hR : 0 < R := by
    unfold R
    rw [sub_pos, div_lt_one (prod_pos fun i _ ↦ cast_pos.mpr (c.hq i).pos)]
    exact_mod_cast c.prod_p_le_prod_q
  have hsize : R < (c.M : ℝ) / L c.n := by
    have hi := c.Ln_div_M_lt
    push_cast at hi
    rw [lt_inv_comm₀ (div_pos hL hM) hR, inv_div] at hi
    exact hi
  have hnorm : a * σnorm (L c.n) ≤ σnorm c.M * R := by
    rw [c.σnorm_ln_eq, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ σnorm c.L' from
      div_nonneg (cast_nonneg _) (cast_nonneg _))).trans ?_
    simpa only [R, mul_assoc] using
      mul_le_mul_of_nonneg_right c.σnorm_M_ge_σnorm_L'_mul hR.le
  have hstrict := hnorm.trans_lt (mul_lt_mul_of_pos_left hsize hσM)
  unfold σnorm at hstrict
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hM.ne',
    div_lt_div_iff_of_pos_right hL] at hstrict
  exact hstrict

/-- Neither discarded nor inserted factors contribute at s. -/
lemma Criterion.keep (c : Criterion) (s : ℕ) (hs : Nat.Prime s) (h2 : s ≠ 2)
    (hp : ¬s ∣ ∏ i, c.p i) (hq : ¬s ∣ ∏ i, c.q i) (hm : ¬s ∣ c.m) :
    c.M.factorization s = (L c.n).factorization s := by
  have hf : ¬s ∣ 4 := by
    intro hd
    have hd2 := hs.dvd_of_dvd_pow (show s ∣ 2 ^ 2 from hd)
    exact h2 ((prime_two.dvd_iff_eq hs.ne_one).mp hd2).symm
  have ha : ¬s ∣ (4 * ∏ i, c.p i) * c.m := by
    simp only [hs.dvd_mul, not_or]
    exact ⟨⟨hf, hp⟩, hm⟩
  have ha0 : 0 < (4 * ∏ i, c.p i) * c.m :=
    mul_pos (mul_pos (by decide) (prod_pos fun i _ ↦ (c.hp i).pos)) c.m_pos
  have hq0 : 0 < ∏ i, c.q i := prod_pos fun i _ ↦ (c.hq i).pos
  rw [c.L_eq_prod_q_mul_L', M, Nat.factorization_mul ha0.ne' c.L'_pos.ne',
      Nat.factorization_mul hq0.ne' c.L'_pos.ne']
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ha,
    Nat.factorization_eq_zero_of_not_dvd hq]

end LcmDev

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
  have hweak := le_trans (le_mul_of_one_le_left
    (show 0 ≤ ∏ i, (1 + (1 : ℝ) / q i) by positivity)
    (show 1 ≤ 1 + g / n by exact le_add_of_nonneg_right (by positivity))) h
  let c : LcmDev.Criterion := ⟨n, hn, p, hp, mp, q, hq, mq, h1, h2, h3, hweak⟩
  refine ⟨c.M, c.M_pos, c.M_lt, ?_, c.gain (1 + g / n) h⟩
  intro s hs
  obtain ⟨hprime, hne, hsp, hsq, hsm⟩ := fixed s hs
  exact c.keep s hprime hne hsp hsq hsm

#print axioms deliver

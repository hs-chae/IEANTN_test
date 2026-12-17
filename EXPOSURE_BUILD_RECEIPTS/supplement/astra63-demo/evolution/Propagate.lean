/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The margin proof adapts lines 988–1020 of Terence Tao's Solutions/Lcm.v2/LcmDev.lean.
The proof it feeds comes from the experimental submission L3-R-d-formal-0.
-/
import Agent
import LcmDev
open ArithmeticFunction hiding log
open Finset Real LcmDev
namespace Propagate
variable {X₀ c : ℝ} {n : ℕ}

lemma budget {ε : ℝ} (h : 0 ≤ ε ∧ ε ≤ 1 / (148 ^ 2 : ℝ)) :
    (1 + 0.149 * ε) * (1 + 3.05 * ε + 3.1 * ε ^ 2 + 1.05 * ε ^ 3) ≤
      1 + 3.2 * ε - 0.01 * ε ^ 2 := by
  have h2 : ε ^ 2 ≤ ε / 20000 := by nlinarith [h.1,h.2]
  have h3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (show ε ≤ 1 by linarith [h.2]) (sq_nonneg ε)]
  have h4 : ε ^ 4 ≤ ε ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h3 h.1]
  linarith only [h2,h3,h4,h.1]

variable (hd : IEANTN.HasPrimeInInterval.logPower X₀ 3) (hc : 5 ≤ c) (hcX : c ≤ Real.log X₀)
theorem margin (hn : X₀ ^ 2 ≤ (n : ℝ)) :
    let C := Criterion.mk' hd hc hcX hn
    (1 + (0.149 : ℝ) / n) * (∏ i, (1 + (1 : ℝ) / C.q i)) ≤
      (∏ i, (1 + (1 : ℝ) / (C.p i * (C.p i + 1)))) * (1 + (3 : ℝ) / (8 * n)) *
      (1 - 4 * (∏ i, (C.p i : ℝ)) / ∏ i, (C.q i : ℝ)) := by
    dsimp only [Criterion.mk']
    have hnp : (0 : ℝ) < n := by exact_mod_cast n_pos hd hc hcX hn
    have hngt := hn_gt hd hc hcX hn
    have hn₀ : 0 ≤ Real.log √(n : ℝ) := (hlog_pos hd hc hcX hn).le
    have h₁ : 1 - (4 : ℝ) *
        (∏ i, (exists_p_primes hd hc hcX hn).choose i : ℝ) /
          ∏ i, ((exists_q_primes hd hc hcX hn).choose i : ℝ) ≥
        1 - 4 * (1 + 1 / 125 : ℝ) ^ 12 * ((1 / 148) * (1 / n)) := by
      grw [pq_ratio_ge hd hc hcX hn, hgap hd hc hcX hn,
        ← inv_n_pow_3_div_2_le hd hc hcX hn]
      simp [field]
    have hnn : 0 ≤ 1 - 4 * (1 + 1 / 125 : ℝ) ^ 12 * ((1 / 148) * (1 / n)) := by
      have : (1 : ℝ) / n ≤ 1 / 148 ^ 2 := by
        rw [div_le_div_iff₀ hnp (by norm_num)]; linarith
      nlinarith
    have := hnn.trans h₁
    have hn' : (0 : ℝ) ≤ 1 / (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) ≤ 1 / 148 ^ 2 :=
      ⟨by positivity, by rw [div_le_div_iff₀ hnp (by norm_num)]; linarith⟩
    grw [prod_q_ge hd hc hcX hn, prod_p_ge hd hc hcX hn, h₁]
    simp_rw [div_eq_mul_one_div (_ ^ (_ : ℝ) : ℝ) (n : ℝ),
      show 3 / (8 * (n : ℝ)) = 3 / 8 * (1 / n) by field_simp, ← one_div_mul_one_div]
    grw [hgap hd hc hcX hn, inv_n_add_sqrt_ge hd hc hcX hn]
    rw [div_eq_mul_one_div (0.149 : ℝ)]
    set ε : ℝ := 1 / (n : ℝ)
    calc
      _ ≤ (1 + 0.149 * ε) * ∏ i : Fin 3, (1 + (1 + 1 / 125 : ℝ) ^ (i + 1 : ℝ) * ε) := by gcongr
      _ = (1 + 0.149 * ε) * ∏ i : Fin 3, (1 + (1.008 : ℝ) ^ (i + 1 : ℝ) * ε) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (prod_epsilon_le (ε := ε) hn') (by positivity)
      _ ≤ _ := budget hn'
      _ ≤ _ := by
        grw [← prod_epsilon_ge hn']
        apply le_of_eq
        simp [field]
        ring_nf

include hd hc hcX in
theorem quantitative (hn : X₀ ^ 2 ≤ (n : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto n ∧
      (1 + (0.149 : ℝ) / n) * (sigma 1 (Nat.lcmUpto n) : ℝ) < (sigma 1 m : ℝ) := by
  let C := Criterion.mk' hd hc hcX hn
  obtain ⟨m, hm, hm', _, hgain⟩ := deliver n C.hn C.p C.q C.hp C.hq C.hp_mono C.hq_mono
    C.h_ord_1 C.h_ord_2 C.h_ord_3 0.149 (by norm_num) (margin hd hc hcX hn) ∅ (by simp)
  exact ⟨m, hm, hm', hgain⟩

theorem original : Lcm.v2.lcmUpto_not_highlyAbundant_of_primeGap := by
  intro c X₀ hc hcX hd n hn ha
  obtain ⟨m, _, hlt, gain⟩ := quantitative hd hc hcX hn
  have hlt' : (sigma 1 m : ℝ) < (sigma 1 (Nat.lcmUpto n) : ℝ) := by
    exact_mod_cast ha m hlt
  have aux := le_mul_of_one_le_left (show (0:ℝ) ≤ sigma 1 (Nat.lcmUpto n) by positivity)
    (show (1:ℝ) ≤ 1 + 0.149 / n by exact le_add_of_nonneg_right (by positivity))
  exact (aux.trans_lt gain).not_ge hlt'.le

#print axioms quantitative
#print axioms original
end Propagate

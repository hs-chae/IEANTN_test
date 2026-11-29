/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiModel
set_option autoImplicit false
namespace RHFrontier.FinitePsiPV.Model
open Finset

def termStep (z term : Nat) : Nat :=
  (term * z / 1000000000) * z / 1000000000

def quantizedPower (z j : Nat) : Nat := (termStep z)^[j] z

theorem atanhLoop_eq_sum (fuel z term j total : Nat) :
    atanhLoop fuel z term j total =
      2 * (total + ∑ i ∈ range fuel,
        ((termStep z)^[i] term) / (2 * (j + i) + 1)) := by
  induction fuel generalizing term j total with
  | zero => simp [atanhLoop]
  | succ fuel ih =>
    rw [atanhLoop, ih, Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply, add_zero]
    simp_rw [Function.iterate_succ_apply]
    simp only [termStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

 theorem atanhLower_eq_sum (z : Nat) :
    atanhLower z = 2 * ∑ i ∈ range 14, quantizedPower z i / (2 * i + 1) := by
  simpa [atanhLower, quantizedPower] using atanhLoop_eq_sum 14 z z 0 0

theorem binaryScale_spec_aux (fuel n p k : Nat) (hp : p = 2 ^ k)
    (hpn : p ≤ n) (hf : n < fuel + p) :
    let pe := binaryScale fuel n p k
    pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ k ≤ pe.2 := by
  induction fuel generalizing p k with
  | zero => omega
  | succ fuel ih =>
    have hp0 : 0 < p := by rw [hp]; positivity
    by_cases h : 2 * p ≤ n
    · have hpow : 2 * p = 2 ^ (k + 1) := by rw [hp, pow_succ]; omega
      have hf' : n < fuel + 2 * p := by omega
      have hnext := ih (2 * p) (k + 1) hpow h hf'
      simpa only [binaryScale, if_pos h] using
        (show (binaryScale fuel n (2 * p) (k + 1)).1 =
            2 ^ (binaryScale fuel n (2 * p) (k + 1)).2 ∧
          (binaryScale fuel n (2 * p) (k + 1)).1 ≤ n ∧
          n < 2 * (binaryScale fuel n (2 * p) (k + 1)).1 ∧
          k ≤ (binaryScale fuel n (2 * p) (k + 1)).2 from
          ⟨hnext.1, hnext.2.1, hnext.2.2.1, le_trans (by omega) hnext.2.2.2⟩)
    · simpa only [binaryScale, if_neg h] using
        (show p = 2 ^ k ∧ p ≤ n ∧ n < 2 * p ∧ k ≤ k from
          ⟨hp, hpn, by omega, le_rfl⟩)

theorem binaryScale_spec (n : Nat) (hn : 2 ≤ n) (hN : n ≤ 10000) :
    let pe := binaryScale (n + 1) n 1 0
    pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 13 := by
  let pe := binaryScale (n + 1) n 1 0
  change pe.1 = 2 ^ pe.2 ∧ pe.1 ≤ n ∧ n < 2 * pe.1 ∧ pe.2 ≤ 13
  have h := binaryScale_spec_aux (n + 1) n 1 0 (by decide) (by omega) (by omega)
  have hk : pe.2 ≤ 13 := by
    by_contra hnot
    have h14 : 14 ≤ pe.2 := by omega
    have hpow : 2 ^ 14 ≤ 2 ^ pe.2 := Nat.pow_le_pow_right (by decide) h14
    have hNpow : 2 ^ pe.2 ≤ 10000 := by
      rw [← h.1]
      exact le_trans h.2.1 hN
    norm_num at hpow
    omega
  exact ⟨h.1, h.2.1, h.2.2.1, hk⟩

#print axioms atanhLoop_eq_sum
#print axioms atanhLower_eq_sum
#print axioms binaryScale_spec_aux
#print axioms binaryScale_spec
end RHFrontier.FinitePsiPV.Model

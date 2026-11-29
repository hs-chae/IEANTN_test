/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FastLog
import Mathlib.Data.Nat.Factorization.PrimePow

namespace PsiFast
open RHFrontier.FinitePsiPV

theorem strip_spec (f n p : ℕ) (hn : 0 < n) (hp : 2 ≤ p) (hf : n ≤ f) :
    Model.stripFactors f n p = 1 ↔ ∃ k : ℕ, p^k = n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    change ((if n % p = 0 then Model.stripFactors f (n/p) p else n) = 1) ↔ _
    by_cases hd : n % p = 0
    · rw [ite_eq_left hd]
      have hdvd := Nat.dvd_of_mod_eq_zero hd
      have he := Nat.div_mul_cancel hdvd
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hlt : n / p < n := Nat.div_lt_self hn (by omega)
      rw [ih _ hpos (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k+1, by rw [pow_succ, hk, he]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          simp at hk
          have H : p ≤ n := Nat.le_of_dvd hn hdvd
          omega
        | succ k =>
          exact ⟨k, by rw [← hk, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p)]⟩
    · rw [ite_eq_right hd]
      constructor
      · intro h
        exact ⟨0, by simpa using h.symm⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simpa using hk.symm
        | succ k =>
          have hh : p ∣ n := by rw [← hk, pow_succ]; exact dvd_mul_left p _
          exact False.elim (hd (Nat.mod_eq_zero_of_dvd hh))

theorem minFac_power (n : ℕ) (hn : 2 ≤ n) :
    IsPrimePow n ↔ ∃ k : ℕ, n.minFac ^ k = n := by
  rw [isPrimePow_nat_iff]
  constructor
  · rintro ⟨p,k,hp,hk,rfl⟩
    exact ⟨k, by rw [hp.pow_minFac hk.ne']⟩
  · rintro ⟨k,hk⟩
    refine ⟨n.minFac,k,Nat.minFac_prime (by omega),?_,hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ k => omega

def label (n : ℕ) : ℕ := if IsPrimePow n then n.minFac else 0

theorem trial_spec (f n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p)
    (hm : p ≤ n.minFac) (hf : n < f + p) (hpn : p ≤ n) :
    Model.primePowerLoop f n p = label n := by
  induction f generalizing p with
  | zero => omega
  | succ f ih =>
    change (if p ≤ n / p then (if n % p = 0 then
      (if Model.stripFactors (n+1) n p = 1 then p else 0)
      else Model.primePowerLoop f n (p+1)) else n) = label n
    by_cases hc : p ≤ n / p
    · rw [ite_eq_left hc]
      by_cases hd : n % p = 0
      · rw [ite_eq_left hd]
        have hEq : p = n.minFac := le_antisymm hm
          (Nat.minFac_le_of_dvd hp (Nat.dvd_of_mod_eq_zero hd))
        have H := (strip_spec (n+1) n p (by omega) hp (by omega))
        rw [hEq, ← minFac_power n hn] at H
        rw [hEq]
        by_cases hh : IsPrimePow n
        · simp [label, hh, H.mpr hh]
        · simp [label, hh, mt H.mp hh]
      · rw [ite_eq_right hd]
        have hlt : p < n.minFac := lt_of_le_of_ne hm (by
          intro h
          exact hd (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n)))
        exact ih (p+1) (by omega) (by omega) (by omega)
          (Nat.le_trans (by omega : p+1 ≤ n.minFac) (Nat.minFac_le (by omega)))
    · rw [ite_eq_right hc]
      have hP : n.Prime := by
        by_contra H
        have hh := Nat.minFac_le_div (by omega : 0 < n) H
        have hh' : n / n.minFac ≤ n / p := Nat.div_le_div_left hm (by omega)
        omega
      simp [label, hP.isPrimePow, hP.minFac_eq]

theorem pp_spec (n : ℕ) : Model.primePowerBase n = label n := by
  by_cases hn : n < 2
  · have h : ¬ IsPrimePow n := fun H => by have := H.two_le; omega
    simp [Model.primePowerBase, hn, h, label]
  · have h2 := (Nat.minFac_prime (n := n) (by omega)).two_le
    simp only [Model.primePowerBase, hn, ite_false]
    exact trial_spec (n+1) n 2 (by omega) (by decide) h2 (by omega) (by omega)

end PsiFast

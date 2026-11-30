/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

/-! Pure mathematical correctness of the boolean trial-division model.
Source correspondence and C execution refinement are separate obligations. -/
set_option autoImplicit false
namespace ButheRepair.BooleanPrimeMath

def primeLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, p =>
    if p ≤ n / p then
      if n % p = 0 then 0 else primeLoop fuel n (p + 1)
    else 1

def isPrimeValue (n : ℕ) : ℕ :=
  if n < 2 then 0 else primeLoop (n + 1) n 2

theorem primeLoop_correct (fuel n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p)
    (hmin : p ≤ n.minFac) (hbudget : n + 1 ≤ fuel + p) :
    primeLoop fuel n p = if Nat.Prime n then 1 else 0 := by
  have positive : 0 < n := by omega
  have minLe : n.minFac ≤ n := Nat.minFac_le positive
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    rw [primeLoop]
    by_cases guard : p ≤ n / p
    · rw [if_pos guard]
      by_cases divides : n % p = 0
      · rw [if_pos divides]
        have dvd : p ∣ n := Nat.dvd_of_mod_eq_zero divides
        have isMin : p = n.minFac :=
          Nat.le_antisymm hmin (Nat.minFac_le_of_dvd hp dvd)
        have notPrime : ¬Nat.Prime n := by
          intro prime
          have pn : p = n := isMin.trans prime.minFac_eq
          rw [pn, Nat.div_self positive] at guard
          omega
        rw [if_neg notPrime]
      · rw [if_neg divides]
        have notMin : p ≠ n.minFac := by
          intro equality
          apply divides
          rw [equality]
          exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
        have nextMin : p + 1 ≤ n.minFac := by omega
        exact ih (p + 1) (by omega) nextMin (by omega)
    · rw [if_neg guard]
      have prime : Nat.Prime n := by
        by_contra notPrime
        have small := Nat.minFac_le_div positive notPrime
        have quotient : n / n.minFac ≤ n / p :=
          Nat.div_le_div_left hmin (by omega : 0 < p)
        exact guard (hmin.trans (small.trans quotient))
      rw [if_pos prime]

theorem isPrimeValue_correct (n : ℕ) :
    isPrimeValue n = if Nat.Prime n then 1 else 0 := by
  by_cases hn : 2 ≤ n
  · rw [isPrimeValue, if_neg (by omega)]
    exact primeLoop_correct (n + 1) n 2 hn (by omega)
      (Nat.minFac_prime (by omega)).two_le (by omega)
  · have notPrime : ¬Nat.Prime n := fun prime => hn prime.two_le
    rw [isPrimeValue, if_pos (by omega), if_neg notPrime]

#print axioms primeLoop_correct
#print axioms isPrimeValue_correct
end ButheRepair.BooleanPrimeMath

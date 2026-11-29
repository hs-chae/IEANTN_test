/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiModel
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Mathematical correctness of the exact terminating Nat model supplied by
the C-source verification workstream. Source/AST correspondence and the actual
C-while-to-model refinement are separate obligations, not assumed platform facts. -/

namespace RHFrontier.PNT

open RHFrontier.FinitePsiPV.Model

theorem stripFactors_eq_one_iff (p fuel n : ℕ) (hp : 2 ≤ p) (hn : 0 < n)
    (hf : n ≤ fuel) : stripFactors fuel n p = 1 ↔ ∃ k : ℕ, n = p ^ k := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases divides : n % p = 0
    · rw [stripFactors, if_pos divides]
      have dvd : p ∣ n := Nat.dvd_of_mod_eq_zero divides
      have ple : p ≤ n := Nat.le_of_dvd hn dvd
      have quotientPos : 0 < n / p := Nat.div_pos ple (by omega)
      have quotientLt : n / p < n := Nat.div_lt_self hn (by omega)
      have quotientFuel : n / p ≤ fuel := by omega
      rw [ih (n / p) quotientPos quotientFuel]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        calc
          n = p * (n / p) := (Nat.mul_div_cancel' dvd).symm
          _ = p * p ^ k := by rw [hk]
          _ = p ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp only [pow_zero] at hk; omega
        | succ k =>
          refine ⟨k, ?_⟩
          rw [hk, pow_succ]
          exact Nat.mul_div_cancel _ (by omega)
    · rw [stripFactors, if_neg divides]
      constructor
      · intro h
        exact ⟨0, by simpa using h⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simpa using hk
        | succ k =>
          have : n % p = 0 := by rw [hk, pow_succ]; simp
          exact False.elim (divides this)

#print axioms stripFactors_eq_one_iff

theorem minFac_power_iff_prime_power (n : ℕ) (hn : 2 ≤ n) :
    (∃ k : ℕ, n = n.minFac ^ k) ↔ IsPrimePow n := by
  constructor
  · rintro ⟨k, hk⟩
    have positive : 0 < k := by
      by_contra h
      have zero : k = 0 := by omega
      simp only [zero, pow_zero] at hk
      omega
    exact (isPrimePow_nat_iff n).mpr
      ⟨n.minFac, k, Nat.minFac_prime (by omega), positive, hk.symm⟩
  · intro power
    obtain ⟨k, _, _, hk⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp power
    exact ⟨k, hk⟩

#print axioms minFac_power_iff_prime_power

theorem primePowerLoop_correct (fuel n p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p)
    (hmin : p ≤ n.minFac) (hbudget : n + 1 ≤ fuel + p) :
    primePowerLoop fuel n p = if IsPrimePow n then n.minFac else 0 := by
  have positive : 0 < n := by omega
  have minLe : n.minFac ≤ n := Nat.minFac_le positive
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    rw [primePowerLoop]
    by_cases guard : p ≤ n / p
    · rw [if_pos guard]
      by_cases divides : n % p = 0
      · rw [if_pos divides]
        have dvd : p ∣ n := Nat.dvd_of_mod_eq_zero divides
        have isMin : p = n.minFac :=
          Nat.le_antisymm hmin (Nat.minFac_le_of_dvd hp dvd)
        have stripIff : stripFactors (n + 1) n p = 1 ↔ IsPrimePow n := by
          rw [stripFactors_eq_one_iff p (n + 1) n hp positive (by omega), isMin]
          exact minFac_power_iff_prime_power n hn
        by_cases power : IsPrimePow n
        · have one := stripIff.mpr power
          rw [if_pos one, if_pos power]
          exact isMin
        · have notOne : stripFactors (n + 1) n p ≠ 1 := fun h => power (stripIff.mp h)
          simp only [notOne, ↓reduceIte, power]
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
      simp only [prime.isPrimePow, ↓reduceIte, prime.minFac_eq]

#print axioms primePowerLoop_correct

theorem primePowerBase_correct (n : ℕ) (hn : 2 ≤ n) :
    primePowerBase n = if IsPrimePow n then n.minFac else 0 := by
  rw [primePowerBase, if_neg (by omega)]
  exact primePowerLoop_correct (n + 1) n 2 hn (by omega)
    (Nat.minFac_prime (by omega)).two_le (by omega)

#print axioms primePowerBase_correct

theorem log_primePowerBase_eq_vonMangoldt (n : ℕ) :
    Real.log (primePowerBase n) = ArithmeticFunction.vonMangoldt n := by
  by_cases hn : 2 ≤ n
  · rw [primePowerBase_correct n hn, ArithmeticFunction.vonMangoldt_apply]
    split_ifs <;> simp
  · have small : n = 0 ∨ n = 1 := by omega
    rcases small with rfl | rfl <;> simp [primePowerBase]

#print axioms log_primePowerBase_eq_vonMangoldt

theorem psi_eq_sum_primePowerBase (N : ℕ) :
    Chebyshev.psi N = ∑ n ∈ Finset.Icc 2 N, Real.log (primePowerBase n) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  symm
  calc
    ∑ n ∈ Finset.Icc 2 N, Real.log (primePowerBase n) =
        ∑ n ∈ Finset.Icc 2 N, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n _
      exact log_primePowerBase_eq_vonMangoldt n
    _ = ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_subset
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro n hn notMem
        simp only [Finset.mem_Icc] at hn notMem
        have small : n = 0 ∨ n = 1 := by omega
        rcases small with rfl | rfl <;> simp

#print axioms psi_eq_sum_primePowerBase

end RHFrontier.PNT

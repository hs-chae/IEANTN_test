/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaModel
import PrimePowerBaseCorrect
import FiniteLogBounds
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Model
open Real RHFrontier.FinitePsiPV.Model RHFrontier.PNT

theorem primePowerBase_eq_self_iff_prime (n : Nat) (hn : 2 ≤ n) :
    primePowerBase n = n ↔ Nat.Prime n := by
  constructor
  · intro same
    by_cases power : IsPrimePow n
    · rw [primePowerBase_correct n hn, if_pos power] at same
      have prime := Nat.minFac_prime (show n ≠ 1 by omega)
      simpa only [same] using prime
    · simp only [primePowerBase_correct n hn, if_neg power] at same
      omega
  · intro prime
    simp only [primePowerBase_correct n hn, if_pos prime.isPrimePow, prime.minFac_eq]

theorem theta_nat_succ (n : Nat) :
    Chebyshev.theta (n+1 : Nat) = Chebyshev.theta n +
      (if Nat.Prime (n+1) then Real.log (n+1 : Nat) else 0) := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  simp only [Nat.floor_natCast, Finset.sum_filter]
  exact Finset.sum_Icc_succ_top (by omega : 0 ≤ n+1)
    (fun p : Nat => if p.Prime then Real.log p else 0)

theorem ledger_bounds (n : Nat) (bound : n ≤ 12000) :
    ((ledger n).1 : Real) ≤ 1000000000 * Chebyshev.theta n ∧
      1000000000 * Chebyshev.theta n ≤
        ((ledger n).1 : Real) + 896 * ((ledger n).2 : Real) := by
  induction n with
  | zero => norm_num [ledger, Chebyshev.theta]
  | succ n ih =>
    have old := ih (by omega : n ≤ 12000)
    rw [ledger, theta_nat_succ]
    cases n with
    | zero => simpa [addEntry, primePowerBase] using old
    | succ n =>
      have input : 2 ≤ n+1+1 := by omega
      by_cases prime : Nat.Prime (n+1+1)
      · have same := (primePowerBase_eq_self_iff_prime (n+1+1) input).mpr prime
        have logs := RHFrontier.FinitePsiPV.LogBounds.logLower_spec (n+1+1)
          input (by omega)
        push_cast at old logs
        simp only [addEntry, same, ite_true, if_pos prime, Nat.cast_add,
          Nat.cast_one]
        constructor <;> linarith [old.1, old.2, logs.1, logs.2]
      · have different : primePowerBase (n+1+1) ≠ n+1+1 :=
          fun same => prime ((primePowerBase_eq_self_iff_prime _ input).mp same)
        simpa only [addEntry, if_neg different, if_neg prime, add_zero] using old

theorem units_ceiling (d : Nat) : d ≤ 10000*((d+9999)/10000) := by
  have residue := Nat.mod_lt (d+9999) (by omega : 0 < 10000)
  have quotient := Nat.mod_add_div (d+9999) 10000
  omega

theorem right_budget (n C : Nat) (st : Nat × Nat)
    (square : (rightUnits n st)^2 ≤ C^2*(n+1)) :
    (n+1 : Real) - (st.1 : Real)/1000000000 ≤
      ((C : Real)/100000) * Real.sqrt (n+1 : Real) := by
  let units := rightUnits n st
  have ceiling := units_ceiling (1000000000*(n+1)-st.1)
  change 1000000000*(n+1)-st.1 ≤ 10000*units at ceiling
  have integer : 1000000000*(n+1) ≤ st.1 + 10000*units := by omega
  have casted : (units : Real)^2 ≤ (C : Real)^2*((n : Real)+1) := by
    exact_mod_cast square
  have normalized : (units : Real) ≤ (C : Real)*Real.sqrt ((n : Real)+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : Real)+1)]
    exact casted
  have integerR : 1000000000*((n : Real)+1) ≤
      (st.1 : Real) + 10000*(units : Real) := by exact_mod_cast integer
  linarith

theorem left_budget (n C : Nat) (st : Nat × Nat)
    (square : (leftUnits n st)^2 ≤ C^2*n) :
    (n : Real) - (st.1 : Real)/1000000000 ≤
      ((C : Real)/100000) * Real.sqrt (n : Real) := by
  let units := leftUnits n st
  have ceiling := units_ceiling (1000000000*n-st.1)
  change 1000000000*n-st.1 ≤ 10000*units at ceiling
  have integer : 1000000000*n ≤ st.1 + 10000*units := by omega
  have casted : (units : Real)^2 ≤ (C : Real)^2*(n : Real) := by
    exact_mod_cast square
  have normalized : (units : Real) ≤ (C : Real)*Real.sqrt (n : Real) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact casted
  have integerR : 1000000000*(n : Real) ≤
      (st.1 : Real) + 10000*(units : Real) := by exact_mod_cast integer
  linarith

theorem source_square_195 {n : Nat} {before after : Nat × Nat}
    (good : passes n before after = true) (onset : 1427 ≤ n) :
    (rightUnits n after)^2 ≤ 195000^2*(n+1) := by
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

theorem source_square_196363 {n : Nat} {before after : Nat × Nat}
    (good : passes n before after = true) (onset : 1423 ≤ n) :
    (rightUnits n after)^2 ≤ 196363^2*(n+1) := by
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

theorem source_square_left_21 {n : Nat} {before after : Nat × Nat}
    (good : passes n before after = true) (onset : 1000 ≤ n) (prime : Nat.Prime n) :
    (leftUnits n before)^2 ≤ 210000^2*n := by
  have same := (primePowerBase_eq_self_iff_prime n (by omega)).mpr prime
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

#print axioms primePowerBase_eq_self_iff_prime
#print axioms theta_nat_succ
#print axioms ledger_bounds
end ButheRepair.ThetaPV.Model

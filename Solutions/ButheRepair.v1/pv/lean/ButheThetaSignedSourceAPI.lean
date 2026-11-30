/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaSignedVerified
import ButheThetaSourceAPI
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Signed.SourceAPI
open Model Real

theorem lower_raw {x : Real} (lo : 1000≤x) (hi : x<12001) :
    (1/20 : Real)*Real.sqrt x ≤ x-Chebyshev.theta x := by
  have positive : 0≤x := by linarith
  have floorLower : 1000≤⌊x⌋₊ := Nat.le_floor lo
  have floorUpper : ⌊x⌋₊≤12000 := by
    by_contra bad
    have next : (12001 : Real) ≤ (⌊x⌋₊ : Real) := by
      exact_mod_cast (show 12001≤⌊x⌋₊ by omega)
    have floorBound := Nat.floor_le positive
    linarith
  have checked := Verified.all_cells ⌊x⌋₊ (by omega) floorUpper
  have budget := integer_budget floorLower (lower_cell (by omega) checked)
  have wordBound := (ledger_bounds ⌊x⌋₊ floorUpper).2
  have thetaBound : Chebyshev.theta x ≤
      (upperWord (ledger ⌊x⌋₊) : Real)/1000000000 := by
    rw [Chebyshev.theta_eq_theta_coe_floor]
    have expansion : (upperWord (ledger ⌊x⌋₊) : Real) =
        ((ledger ⌊x⌋₊).1 : Real)+896*((ledger ⌊x⌋₊).2 : Real) := by
      simp only [upperWord,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [expansion,wordBound]
  calc
    (1/20 : Real)*Real.sqrt x ≤ (1/20 : Real)*Real.sqrt ((⌊x⌋₊ : Real)+1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.lt_floor_add_one x).le) (by norm_num)
    _ ≤ (⌊x⌋₊ : Real)-(upperWord (ledger ⌊x⌋₊) : Real)/1000000000 := budget
    _ ≤ x-Chebyshev.theta x := sub_le_sub (Nat.floor_le positive) thetaBound

theorem prime_left_raw (n : Nat) (prime : Nat.Prime n) (lo : 1000≤n) (hi : n≤12000) :
    (n : Real)-Chebyshev.theta (n-1 : Nat) ≤ (209/100 : Real)*Real.sqrt n := by
  have square := left_square209 lo prime (Verified.all_cells n (by omega) hi)
  have budget := left_budget n 209000 (ledger (n-1)) square
  have lower := (ledger_bounds (n-1) (by omega)).1
  have budget' : (n : Real)-((ledger (n-1)).1 : Real)/1000000000 ≤
      (209/100 : Real)*Real.sqrt n := by
    simpa only [Nat.cast_ofNat,show (209000 : Real)/100000 = (209/100 : Real) by norm_num]
      using budget
  linarith only [budget',lower]

/-- New kernel postchecks consume the SAME accepted C source-prefix states. -/
structure SignedOutput : Prop where
  sourceAccepted : Consumer.SourceAccepted
  lower : ∀ x : Real, 1000≤x → x<12001 → (1/20 : Real)*Real.sqrt x ≤ x-Chebyshev.theta x
  primeLeft : ∀ n : Nat, Nat.Prime n → 1000≤n → n≤12000 →
    (n : Real)-Chebyshev.theta (n-1 : Nat) ≤ (209/100 : Real)*Real.sqrt n

theorem actual_output : SignedOutput :=
  ⟨ButheRepair.ThetaPV.Verified.source_main,fun _ => lower_raw,prime_left_raw⟩

theorem theta_lower_005 {x : Real} (lo : 1000≤x) (hi : x<12001) :
    (1/20 : Real)*Real.sqrt x ≤ x-Chebyshev.theta x :=
  actual_output.lower x lo hi

theorem prime_left_209 (n : Nat) (prime : Nat.Prime n) (lo : 1000≤n) (hi : n≤12000) :
    (n : Real)-Chebyshev.theta (n-1 : Nat) ≤ (209/100 : Real)*Real.sqrt n :=
  actual_output.primeLeft n prime lo hi

theorem prime_left_strict_21 (n : Nat) (prime : Nat.Prime n) (lo : 1000≤n) (hi : n≤12000) :
    (n : Real)-Chebyshev.theta (n-1 : Nat) < (21/10 : Real)*Real.sqrt n := by
  have upper := prime_left_209 n prime lo hi
  have positive : 0<Real.sqrt (n : Real) := Real.sqrt_pos.2 (by
    have : (1000 : Real) ≤ (n : Real) := by exact_mod_cast lo
    linarith)
  linarith

#print axioms actual_output
#print axioms theta_lower_005
#print axioms prime_left_209
#print axioms prime_left_strict_21
end ButheRepair.ThetaPV.Signed.SourceAPI

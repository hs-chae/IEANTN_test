/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaMath
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Signed
open Model RHFrontier.FinitePsiPV.Model

/-! Kernel postprocessing of the unchanged actual C log-prefix states. -/
def upperWord (st : Nat × Nat) : Nat := st.1 + 896*st.2
def gapWord (n : Nat) (st : Nat × Nat) : Nat := 1000000000*n-upperWord st
def lowerCell (n : Nat) (st : Nat × Nat) : Bool :=
  decide (n<1000) || (decide (upperWord st ≤ 1000000000*n) &&
    decide (1000000000^2*(n+1) ≤ (20*gapWord n st)^2))
def leftCell (n : Nat) (st : Nat × Nat) : Bool :=
  decide (n<1000) || decide (primePowerBase n ≠ n) ||
    decide ((leftUnits n st)^2 ≤ 209000^2*n)
def cell (n : Nat) (before : Nat × Nat) : Bool :=
  lowerCell n (addEntry n before) && leftCell n before
def block : Nat → Nat → Nat × Nat → Bool
  | 0, _, _ => true
  | len+1, n, st =>
    let next := addEntry n st
    cell n st && block len (n+1) next

theorem block_spec (len n : Nat) (hn : 0 < n)
    (run : block len n (ledger (n-1)) = true) :
    ∀ m, n ≤ m → m < n+len → cell m (ledger (m-1)) = true := by
  induction len generalizing n with
  | zero => intro m hm hM; omega
  | succ len ih =>
    have step : addEntry n (ledger (n-1)) = ledger n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [ledger,Nat.succ_eq_add_one]
    simp only [block,Bool.and_eq_true] at run
    intro m hm hM
    by_cases same : m=n
    · subst m
      exact run.1
    · apply ih (n+1) (by omega) _ m (by omega) (by omega)
      simpa only [step,Nat.add_sub_cancel] using run.2

theorem extend {n len : Nat} {st : Nat × Nat} (hn : 0 < n)
    (valid : ∀ m, 2 ≤ m → m < n → cell m (ledger (m-1)) = true)
    (state : st = ledger (n-1)) (run : block len n st = true) :
    ∀ m, 2 ≤ m → m < n+len → cell m (ledger (m-1)) = true := by
  subst st
  intro m hm hM
  by_cases old : m<n
  · exact valid m hm old
  · exact block_spec len n hn run m (by omega) hM

theorem integer_budget {n : Nat} {st : Nat × Nat} (lower : 1000 ≤ n)
    (good : lowerCell n st = true) :
    (1/20 : Real)*Real.sqrt ((n : Real)+1) ≤
      (n : Real)-(upperWord st : Real)/1000000000 := by
  have data : upperWord st ≤ 1000000000*n ∧
      1000000000^2*(n+1) ≤ (20*gapWord n st)^2 := by
    simpa only [lowerCell,show ¬n<1000 by omega,decide_false,Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq] using good
  have gap : (gapWord n st : Real) = 1000000000*(n : Real)-(upperWord st : Real) := by
    simp only [gapWord,Nat.cast_sub data.1,Nat.cast_mul,Nat.cast_ofNat]
  have square : (1000000000 : Real)^2*((n : Real)+1) ≤
      (20*(gapWord n st : Real))^2 := by
    exact_mod_cast data.2
  have rootSquare := Real.sq_sqrt (by positivity : 0 ≤ (n : Real)+1)
  have gapPositive : 0 ≤ (gapWord n st : Real) := Nat.cast_nonneg _
  have rootPositive := Real.sqrt_nonneg ((n : Real)+1)
  have scaled : 1000000000*Real.sqrt ((n : Real)+1) ≤ 20*(gapWord n st : Real) := by
    nlinarith
  linarith

theorem lower_cell {n : Nat} (hn : 0<n)
    (good : cell n (ledger (n-1)) = true) : lowerCell n (ledger n) = true := by
  have step : addEntry n (ledger (n-1)) = ledger n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    simp [ledger,Nat.succ_eq_add_one]
  simp only [cell,step,Bool.and_eq_true] at good
  exact good.1

theorem left_square209 {n : Nat} (lo : 1000≤n) (prime : Nat.Prime n)
    (good : cell n (ledger (n-1)) = true) :
    (leftUnits n (ledger (n-1)))^2 ≤ 209000^2*n := by
  have same := (primePowerBase_eq_self_iff_prime n (by omega)).mpr prime
  simp only [cell,Bool.and_eq_true] at good
  have checked := good.2
  simpa [leftCell,show ¬n<1000 by omega,same] using checked

#print axioms block_spec
#print axioms integer_budget
end ButheRepair.ThetaPV.Signed

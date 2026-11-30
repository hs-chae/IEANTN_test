/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiModel
import Mathlib.NumberTheory.Chebyshev
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Model
open RHFrontier.FinitePsiPV.Model

def addEntry (n : Nat) (st : Nat × Nat) : Nat × Nat :=
  let p := primePowerBase n
  if p = n then (st.1 + logLower p, st.2 + 1) else st

def ledger : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => addEntry (n+1) (ledger n)

def rightUnits (n : Nat) (st : Nat × Nat) : Nat :=
  (1000000000*(n+1) - st.1 + 9999)/10000

def leftUnits (n : Nat) (st : Nat × Nat) : Nat :=
  (1000000000*n - st.1 + 9999)/10000

def passes (n : Nat) (before after : Nat × Nat) : Bool :=
  decide (rightUnits n after ≤ 1000000000) &&
  (decide (n < 1423) || decide ((rightUnits n after)^2 ≤ 196363^2*(n+1))) &&
  (decide (n < 1427) || decide ((rightUnits n after)^2 ≤ 195000^2*(n+1))) &&
  decide (leftUnits n before ≤ 1000000000) &&
  (decide (n < 1000) || decide (primePowerBase n ≠ n) ||
    decide ((leftUnits n before)^2 ≤ 210000^2*n))

def checkBlock : Nat → Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _, st => some st
  | len+1, n, st =>
    let next := addEntry n st
    if passes n st next then checkBlock len (n+1) next else none

theorem checkBlock_spec (len n : Nat) (hn : 0 < n) {st : Nat × Nat}
    (run : checkBlock len n (ledger (n-1)) = some st) :
    st = ledger (n+len-1) ∧
      ∀ m, n ≤ m → m < n+len → passes m (ledger (m-1)) (ledger m) = true := by
  induction len generalizing n with
  | zero =>
    simp only [checkBlock, Option.some.injEq] at run
    exact ⟨by simpa using run.symm, by omega⟩
  | succ len ih =>
    have step : addEntry n (ledger (n-1)) = ledger n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [ledger, Nat.succ_eq_add_one]
    simp only [checkBlock, step] at run
    split at run
    next good =>
      have rest := ih (n+1) (by omega) (by simpa using run)
      refine ⟨by convert rest.1 using 2 <;> omega, ?_⟩
      intro m hm hM
      by_cases same : m = n
      · subst m
        exact good
      · exact rest.2 m (by omega) (by omega)
    next => contradiction

end ButheRepair.ThetaPV.Model

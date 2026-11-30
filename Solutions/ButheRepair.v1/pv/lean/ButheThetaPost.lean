/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaModel
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Post
open Model

/-! Exact kernel postprocessing of the retained source-state prefix, not a new C program. -/
def cell (n : Nat) (st : Nat × Nat) : Bool :=
  decide (st.1 + 896*st.2 ≤ 1000000000*n) &&
  (decide (n < 2657) || decide (3000 ≤ n) ||
    decide ((rightUnits n st)^2 ≤ 179000^2*(n+1))) &&
  (decide (n < 3000) || decide (3200 ≤ n) ||
    decide ((rightUnits n st)^2 ≤ 182000^2*(n+1))) &&
  (decide (n < 3200) || decide (3400 ≤ n) ||
    decide ((rightUnits n st)^2 ≤ 190000^2*(n+1)))

def block : Nat → Nat → Nat × Nat → Bool
  | 0, _, _ => true
  | len+1, n, st =>
    let next := addEntry n st
    cell n next && block len (n+1) next

theorem block_spec (len n : Nat) (hn : 0 < n)
    (run : block len n (ledger (n-1)) = true) :
    ∀ m, n ≤ m → m < n+len → cell m (ledger m) = true := by
  induction len generalizing n with
  | zero => intro m hm hM; omega
  | succ len ih =>
    have step : addEntry n (ledger (n-1)) = ledger n := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [ledger, Nat.succ_eq_add_one]
    simp only [block, step, Bool.and_eq_true] at run
    intro m hm hM
    by_cases same : m = n
    · subst m
      exact run.1
    · exact ih (n+1) (by omega) (by simpa using run.2) m (by omega) (by omega)

theorem sign {n : Nat} {st : Nat × Nat} (good : cell n st = true) :
    st.1 + 896*st.2 ≤ 1000000000*n := by
  simp only [cell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

theorem square_179 {n : Nat} {st : Nat × Nat} (good : cell n st = true)
    (lo : 2657 ≤ n) (hi : n < 3000) :
    (rightUnits n st)^2 ≤ 179000^2*(n+1) := by
  simp only [cell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

theorem square_182 {n : Nat} {st : Nat × Nat} (good : cell n st = true)
    (lo : 3000 ≤ n) (hi : n < 3200) :
    (rightUnits n st)^2 ≤ 182000^2*(n+1) := by
  simp only [cell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

theorem square_190 {n : Nat} {st : Nat × Nat} (good : cell n st = true)
    (lo : 3200 ≤ n) (hi : n < 3400) :
    (rightUnits n st)^2 ≤ 190000^2*(n+1) := by
  simp only [cell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at good
  omega

#print axioms block_spec
#print axioms sign
#print axioms square_179
#print axioms square_182
#print axioms square_190
end ButheRepair.ThetaPV.Post

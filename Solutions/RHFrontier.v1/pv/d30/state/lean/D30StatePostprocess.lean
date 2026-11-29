/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StateProvider
set_option autoImplicit false
namespace RHFrontier.D30.Postprocess
open Psi2

/-- A new kernel-only predicate on the unchanged program's state words. -/
def passes (n : Nat) (words : Nat × Nat) : Bool :=
  let ml := leftMilli n words
  let mr := rightMilli n words
  decide (ml*ml ≤ (7121210*7121210)*n) &&
    decide (mr*mr ≤ (7121210*7121210)*(n+1))

def block : Nat → Nat → (Nat × Nat) → Option (Nat × Nat)
  | 0, _, st => some st
  | len+1, n, st =>
    let next := addEntry n st
    if n < 2000 || passes n next then block len (n+1) next else none

theorem block_spec (len n : Nat) (hn : 0 < n) {st : Nat × Nat}
    (run : block len n (ledger (n-1)) = some st) :
    st = ledger (n+len-1) ∧
      ∀ m, n ≤ m → m < n+len → 2000 ≤ m → passes m (ledger m) = true := by
  induction len generalizing n with
  | zero =>
    simp only [block, Option.some.injEq] at run
    exact ⟨by simpa using run.symm, by omega⟩
  | succ len ih =>
    have he : addEntry n (ledger (n-1)) = ledger n := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [ledger]
    simp only [block, he] at run
    split at run
    next hc =>
      have ht := ih (n+1) (by omega) (by simpa using run)
      refine ⟨by convert ht.1 using 2 <;> omega, ?_⟩
      intro m hm hM h2000
      by_cases heq : m = n
      · subst m
        simpa [show ¬ n < 2000 by omega] using hc
      · exact ht.2 m (by omega) (by omega) h2000
    next => contradiction
end RHFrontier.D30.Postprocess

#print axioms RHFrontier.D30.Postprocess.block_spec

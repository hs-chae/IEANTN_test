/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StateProjection
set_option autoImplicit false
namespace RHFrontier.D30.State
open Psi2 Psi2.Run Psi2.Source

theorem chunk_take {len f n k : Nat} {input output : Nat × Nat}
    (hk : k ≤ len) (whole : chunk len f n input = some output) :
    ∃ middle, chunk k f n input = some middle := by
  induction k generalizing len f n input with
  | zero => exact ⟨input, rfl⟩
  | succ k ih =>
    cases len with
    | zero => omega
    | succ len =>
      cases f with
      | zero => simp [chunk] at whole
      | succ f =>
        simp only [chunk] at whole
        split at whole
        next hs =>
          rcases ih (by omega) whole with ⟨middle, hm⟩
          exact ⟨middle, by simpa only [chunk, hs, ite_true] using hm⟩
        next => contradiction

/-- The same accepted prefix exposes both actual source execution and its
independently proved arithmetic state. -/
theorem chunk_prefix_source_ledger {len f n k : Nat} {input output : Nat × Nat}
    (hn : 0 < n) (state : input = ledger (n-1)) (hk : k ≤ len)
    (whole : chunk len f n input = some output) :
    SourceTrace n input (n+k) (ledger (n+k-1)) := by
  subst input
  rcases chunk_take hk whole with ⟨middle, hmid⟩
  have heq := (checkBlock_spec k n hn (chunk_spec hmid).1).1
  rw [← heq]
  exact chunk_source_trace hmid


/-- Concatenate two accepted portions of the same original checked C trace. -/
theorem chunk_append {a b f n : Nat} {input middle output : Nat × Nat}
    (first : chunk a f n input = some middle)
    (last : chunk b (f-a) (n+a) middle = some output) :
    chunk (a+b) f n input = some output := by
  induction a generalizing f n input with
  | zero =>
    simp only [chunk, Option.some.injEq] at first
    subst middle
    simpa only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] using last
  | succ a ih =>
    cases f with
    | zero => simp [chunk] at first
    | succ f =>
      simp only [chunk] at first
      split at first
      next hs =>
        have he : n+(a+1) = (n+1)+a := by omega
        have hlast : chunk b (f-a) ((n+1)+a) middle = some output := by
          simpa only [Nat.add_sub_add_right, he] using last
        rw [Nat.add_right_comm a 1 b]
        simpa only [chunk, hs, ite_true] using ih first hlast
      next => contradiction

end RHFrontier.D30.State

#print axioms RHFrontier.D30.State.chunk_take
#print axioms RHFrontier.D30.State.chunk_prefix_source_ledger
#print axioms RHFrontier.D30.State.chunk_append

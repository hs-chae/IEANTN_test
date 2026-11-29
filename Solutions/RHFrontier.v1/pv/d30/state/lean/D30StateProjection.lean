/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Psi2Certificate

set_option autoImplicit false
namespace RHFrontier.D30.State
open Psi2 Psi2.Run Psi2.Source

/-- A prefix of the actual selected C loop, with both guard and checked body
executions recorded. No arithmetic ledger update is assumed by this relation. -/
inductive SourceTrace : Nat → (Nat × Nat) → Nat → (Nat × Nat) → Prop
  | refl (n : Nat) (st : Nat × Nat) : SourceTrace n st n st
  | step {n stop : Nat} {st next final : Nat × Nat} (fuel : Nat)
      (guard : expr fuel (cellEnv n st) cellCond = some 1)
      (body : stmt fuel (cellEnv n st) cellBody =
        some (.continuing (cellEnv (n+1) next)))
      (tail : SourceTrace (n+1) next stop final) : SourceTrace n st stop final

theorem chunk_source_trace {len f n : Nat} {input output : Nat × Nat}
    (h : chunk len f n input = some output) :
    SourceTrace n input (n+len) output := by
  induction len generalizing f n input with
  | zero =>
    simp only [chunk, Option.some.injEq] at h
    subst output
    simpa using SourceTrace.refl n input
  | succ len ih =>
    cases f with
    | zero => simp [chunk] at h
    | succ f =>
      simp only [chunk] at h
      split at h
      next hs =>
        have tail := ih h
        have he : n+1+len = n+(len+1) := by omega
        rw [he] at tail
        simp only [goodStep, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact SourceTrace.step f hs.1.1 hs.1.2 tail
      next => contradiction

/-- Transitivity composes actual source steps; it adds no arithmetic premise. -/
theorem trace_trans {a b c : Nat} {x y z : Nat × Nat}
    (first : SourceTrace a x b y) (last : SourceTrace b y c z) :
    SourceTrace a x c z := by
  induction first with
  | refl => exact last
  | step fuel guard body tail ih =>
    exact SourceTrace.step fuel guard body (ih last)

/-- These are the first three declarations of the actual numerical function. -/
def sourceInitialization : List GoldbachDirect.Stmt :=
  match psi_check_endpoint_cells_ast.body with
  | .block statements => statements.take 3
  | _ => []

theorem source_initialization : items 10 [] sourceInitialization =
    some (.continuing (cellEnv 2 (0,0))) := rfl

end RHFrontier.D30.State

#print axioms RHFrontier.D30.State.chunk_source_trace
#print axioms RHFrontier.D30.State.trace_trans
#print axioms RHFrontier.D30.State.source_initialization

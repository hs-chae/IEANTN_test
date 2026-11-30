/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaExecution
import ButheThetaModel
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ButheRepair.ThetaPV.Execution
open GoldbachDirect ButheRepair.ThetaPV.Model

def cellCond : Expr := .binary .le (.variable "n") (.literal (.integer 12000 "ULL"))

def cellBody : Stmt :=
  match theta_check_endpoint_cells_ast.body with
  | .block [_, _, _, .whileLoop _ body, _] => body
  | _ => .block []

def cellEnv (n : Nat) (st : Nat × Nat) : Env :=
  [("terms",st.2),("lower",st.1),("n",n)]

def cellStep : Stmt := .whileLoop cellCond cellBody

def goodStep (f n : Nat) (st : Nat × Nat) : Bool :=
  let next := addEntry n st
  (decide (expr f (cellEnv n st) cellCond = some 1) &&
    decide (stmt f (cellEnv n st) cellBody = some (.continuing (cellEnv (n+1) next)))) &&
    passes n st next

def chunk : Nat → Nat → Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _, _, st => some st
  | _+1, 0, _, _ => none
  | len+1, f+1, n, st =>
    if goodStep f n st then chunk len f (n+1) (addEntry n st) else none

theorem accepted_step {f n : Nat} {st : Nat × Nat} (good : goodStep f n st = true) :
    stmt (f+1) (cellEnv n st) cellStep =
      stmt f (cellEnv (n+1) (addEntry n st)) cellStep := by
  simp only [goodStep, Bool.and_eq_true, decide_eq_true_eq] at good
  unfold cellStep
  rw [stmt, good.1.1, good.1.2]
  rfl

theorem chunk_spec {len f n : Nat} {input output : Nat × Nat}
    (run : chunk len f n input = some output) :
    checkBlock len n input = some output ∧
      stmt f (cellEnv n input) cellStep =
        stmt (f-len) (cellEnv (n+len) output) cellStep := by
  induction len generalizing f n input with
  | zero =>
    simp only [chunk, Option.some.injEq] at run
    subst input
    simp [checkBlock]
  | succ len ih =>
    cases f with
    | zero => simp [chunk] at run
    | succ f =>
      simp only [chunk] at run
      split at run
      next good =>
        have step := accepted_step good
        have rest := ih run
        have nextN : n+1+len = n+(len+1) := by omega
        have nextF : f-len = (f+1)-(len+1) := by omega
        simp only [goodStep, Bool.and_eq_true] at good
        constructor
        · simpa only [checkBlock, good.2, ite_true] using rest.1
        · rw [step, rest.2, nextN, nextF]
      next => contradiction

theorem stop (st : Nat × Nat) :
    stmt 995 (cellEnv 12001 st) cellStep = some (.continuing (cellEnv 12001 st)) := by
  rfl

theorem call_from_loop (f : Nat) (st : Nat × Nat)
    (run : stmt (f+8) (cellEnv 2 (0,0)) cellStep =
      some (.continuing (cellEnv 12001 st))) :
    call (f+14) "theta_check_endpoint_cells" [] = some 0 := by
  change (do
    let result ← stmt (f+13) [] theta_check_endpoint_cells_ast.body
    match result with
    | .returned value => checked value
    | .continuing _ => none) = some 0
  let ret : Stmt := .returnValue (some (.literal (.integer 0 "ULL")))
  have pre : stmt (f+13) [] theta_check_endpoint_cells_ast.body =
    closeScope [] <$> items (f+9) (cellEnv 2 (0,0)) [cellStep,ret] := by rfl
  rw [pre]
  have tail : items (f+9) (cellEnv 2 (0,0)) [cellStep,ret] =
      (do let result ← stmt (f+8) (cellEnv 2 (0,0)) cellStep
          match result with
          | .returned value => some (.returned value)
          | .continuing env => items (f+8) env [ret]) := rfl
  rw [tail,run]
  rfl

theorem extend {n len : Nat} {st out : Nat × Nat} (hn : 0 < n)
    (valid : ∀ m, 2 ≤ m → m < n → passes m (ledger (m-1)) (ledger m) = true)
    (state : st = ledger (n-1))
    (run : chunk len (12996-n) n st = some out) :
    (∀ m, 2 ≤ m → m < n+len → passes m (ledger (m-1)) (ledger m) = true) ∧
      out = ledger (n+len-1) := by
  subst st
  have checked := checkBlock_spec len n hn (chunk_spec run).1
  refine ⟨?_, checked.1⟩
  intro m hm hM
  by_cases old : m < n
  · exact valid m hm old
  · exact checked.2 m (by omega) hM

#print axioms accepted_step
#print axioms chunk_spec
#print axioms call_from_loop
#print axioms extend
end ButheRepair.ThetaPV.Execution

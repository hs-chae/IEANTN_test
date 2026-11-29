/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StateProvider
set_option autoImplicit false
namespace RHFrontier.D30.Initialized
open Psi2 Psi2.Run Psi2.Source
open RHFrontier.D30.State

/-- The actual declarations run from the empty application environment. Their
computed values, rather than an assumed prepared environment, enter the original
source-checking loop-evalPrefix evaluator. -/
def evalPrefix (fuel n : Nat) : Option (Nat × Nat) := do
  let flow ← items 10 [] sourceInitialization
  let env ← match flow with
    | .continuing env => some env
    | .returned _ => none
  let start ← lookup env "n"
  let lower ← lookup env "lower"
  let terms ← lookup env "terms"
  chunk (n-1) fuel start (lower,terms)

theorem prefix_eq_loop (fuel n : Nat) :
    evalPrefix fuel n = chunk (n-1) fuel 2 (0,0) := by
  unfold evalPrefix
  rw [source_initialization]
  rfl

def Projection (n : Nat) (words : Nat × Nat) : Prop :=
  ∃ fuel, evalPrefix fuel n = some words

theorem to_loop {n : Nat} {words : Nat × Nat} (p : Projection n words) :
    SourceProjection n words :=
  Exists.elim p (fun fuel run => ⟨fuel, prefix_eq_loop fuel n ▸ run⟩)

theorem values_eq {n : Nat} {words : Nat × Nat} (hn : 2 ≤ n)
    (p : Projection n words) : words = ledger n :=
  projection_values hn (to_loop p)

theorem source_trace {n : Nat} {words : Nat × Nat} (hn : 2 ≤ n)
    (p : Projection n words) : SourceTrace 2 (0,0) (n+1) words :=
  projection_source_trace hn (to_loop p)

theorem actual_projection (n : Nat) (hn : 2 ≤ n) (hN : n ≤ 12000) :
    ∃ words, Projection n words :=
  Exists.elim (actual_source_projection n hn hN) (fun words projection =>
    Exists.elim projection (fun fuel run =>
      ⟨words, fuel, (prefix_eq_loop fuel n).symm ▸ run⟩))
end RHFrontier.D30.Initialized

#print axioms RHFrontier.D30.Initialized.prefix_eq_loop
#print axioms RHFrontier.D30.Initialized.to_loop
#print axioms RHFrontier.D30.Initialized.values_eq
#print axioms RHFrontier.D30.Initialized.source_trace
#print axioms RHFrontier.D30.Initialized.actual_projection

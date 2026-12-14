import EarlyReturn.Sites

namespace EarlyReturn.Traces
open Inventory

/-- The caller selects the next official occurrence and its operands from all
 previous effects and returns. The continuation may change frames or call sites. -/
structure Call (ε : Type) where
  position : Fin 4520
  operands : Nat → ε

inductive Progress (σ χ α : Type)
  | running (s : σ) | finished (s : σ) | abnormal (s : σ) (reason : Abrupt χ)
  | rejected (s : σ) (source : Fin 4520)

def historical (eval : ε → σ → Result σ χ (Value α × δ)) (s : σ) (c : Call ε) :=
  interpreted (fun x t => Graphs.Result.mapValue Prod.fst (eval x t)) s ((entry c.position).shape.instantiate c.operands)

def independent (id : Nat → κ) (eval : ε → σ → Result σ χ (Value α × δ)) (s : σ) (c : Call ε) :=
  (Graphs.execute id eval s ((entry c.position).publishedShape.instantiate c.operands)).map (Graphs.Result.mapValue Prod.fst)

theorem family_agrees (id : Nat → κ) (eval : ε → σ → Result σ χ (Value α × δ)) :
    historical eval = independent id eval := by
  funext s c; exact (site_graph c.position id c.operands eval s).symm

def step (accept : Fin 4520 → Bool) (run : σ → Call ε → Option (Result σ χ (List (Value α))))
    (choose : σ → Option (Call ε)) (resume_ : σ → List (Value α) → σ) : Progress σ χ α → Progress σ χ α
  | .running s => match choose s with
    | none => .finished s
    | some c => if accept c.position then match run s c with
      | none => .rejected s c.position
      | some (.stop t e) => .abnormal t e
      | some (.ok t vs) => .running (resume_ t vs)
      else .rejected s c.position
  | other => other

def runSteps (one : Progress σ χ α → Progress σ χ α) : Nat → Progress σ χ α → Progress σ χ α
  | 0,s => s
  | n+1,s => runSteps one n (one s)

/-- All finite observations of an arbitrary adaptive chain agree. A divergent
 operand, thrown or erroneous returns, and early termination remain observable.
 `admit` can be the raw-native domain or its dialect-adapted extension. -/
theorem every_prefix (id : Nat → κ) (eval : ε → σ → Result σ χ (Value α × δ)) (admit : Fin 4520 → Bool)
    (choose : σ → Option (Call ε)) (resume_ : σ → List (Value α) → σ) (n : Nat) (s : Progress σ χ α) :
    runSteps (step admit (historical eval) choose resume_) n s =
      runSteps (step admit (independent id eval) choose resume_) n s := by rw [family_agrees id eval]

theorem raw_rejects (eval : ε → σ → Result σ χ (Value α × δ)) (choose : σ → Option (Call ε))
    (resume_ : σ → List (Value α) → σ) (s : σ) (c : Call ε) (select : choose s = some c)
    (bad : (entry c.position).rawAccepted = false) :
    step (fun i => (entry i).rawAccepted) (historical eval) choose resume_ (.running s) = .rejected s c.position := by
  simp [step,select,bad]

end EarlyReturn.Traces

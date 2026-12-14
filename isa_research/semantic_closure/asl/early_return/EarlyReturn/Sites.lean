import EarlyReturn.Inventory
import EarlyReturn.Typing
import EarlyReturn.Graphs

namespace EarlyReturn.Inventory

def entry (i : Fin 4520) : Entry := entries[i.val]'(by rw [size_eq]; exact i.isLt)

def Shape.instantiate (operand : Nat → ε) : Shape → Term ε
  | .bare => .bare
  | .single => .single (operand 0)
  | .tuple n => .tuple ((List.range n).map operand)

def atSite (raw : Bool) (i : Fin 4520) (operand : Nat → ε) : Option (Term ε) :=
  if raw && !(entry i).rawAccepted then none else some ((entry i).shape.instantiate operand)

theorem census_site (raw : Bool) (i : Fin 4520) (operand : Nat → ε)
    (eval : ε → σ → Result σ χ (Value α)) (s : σ) (out : Result σ χ (List (Value α))) :
    ((atSite raw i operand).bind (interpreted eval s) = some out) ↔
      (raw = false ∨ (entry i).rawAccepted = true) ∧ Published eval ((entry i).shape.instantiate operand) s out := by
  cases raw <;> cases h : (entry i).rawAccepted <;> simp [atSite,h,sourced]

theorem dynamic_site (x : Seen) : (entry x.index).shape = x.observed := by
  rw [← x.checked]; simp [entry,Nat.lt_of_lt_of_eq x.index.isLt size_eq.symm]

/-- The independently parsed raw EAC1 syntax and the historical file- and
 dialect-specific parse result have the same source position. -/
theorem independent_site (raw : Bool) (i : Fin 4520) (operand : Nat → ε)
    (eval : ε → σ → Result σ χ (Value α)) (s : σ) (out : Result σ χ (List (Value α))) :
    ((atSite raw i operand).bind (interpreted eval s) = some out) ↔
      (raw = false ∨ (entry i).rawAccepted = true) ∧
        Published eval ((entry i).publishedShape.instantiate operand) s out := by
  rw [← (entry i).sameSyntax]; exact census_site ..

theorem site_graph (i : Fin 4520) (id : Nat → κ) (operand : Nat → ε)
    (eval : ε → σ → Result σ χ (Value α × δ)) (s : σ) :
    (Graphs.execute id eval s ((entry i).publishedShape.instantiate operand)).map (Graphs.Result.mapValue Prod.fst) =
      interpreted (fun e t => Graphs.Result.mapValue Prod.fst (eval e t)) s ((entry i).shape.instantiate operand) := by
  rw [(entry i).sameSyntax]; exact Graphs.projection ..

/-- The actual raw declaration tree determines whether an expression checker is
 called. A successful value check retains the expression service's output. -/
def target (d : Decl) (type : τ) : Typing.Target τ := if d.hasReturn then .value type else .procedure

def rhs (s : Shape) (expr : ε) : Option ε := if s == .bare then none else some expr

theorem site_typing (i : Fin 4520) (type : τ) (expr : ε) (checkExpr : Typing.WithUnit τ → ε → Option α) :
    let e := entry i
    Typing.historical.bind (fun r => Typing.check r checkExpr (target e.decl type) (rhs e.shape expr)) =
      Typing.published.bind (fun r => Typing.check r checkExpr (target e.decl type) (rhs e.shape expr)) ∧
    e.decl.hasReturn = (rhs e.shape expr).isSome := by
  dsimp only
  constructor
  · apply (Typing.partition ..).2
    unfold target rhs; repeat' split <;> simp [Typing.compatible]
  · rw [(entry i).signature]; cases (entry i).shape <;> rfl

theorem independently_typed_site (i : Fin 4520) (type : τ) (expr : ε) (checkExpr : Typing.WithUnit τ → ε → Option α) :
    let e := entry i
    Typing.historical.bind (fun r => Typing.check r checkExpr (target e.decl type) (rhs e.shape expr)) =
      Typing.published.bind (fun r => Typing.check r checkExpr (if e.publishedHasReturn then .value type else .procedure) (rhs e.publishedShape expr)) := by
  dsimp only
  rw [← (entry i).sameSlot,← (entry i).sameSyntax]; exact (site_typing i type expr checkExpr).1

end EarlyReturn.Inventory

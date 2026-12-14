import EarlyReturn.Behavior

namespace EarlyReturn.Typing

/-- A return type slot in the historical checker. `unit` is its empty tuple type. -/
inductive Target (τ : Type) | procedure | unit | value (t : τ)
inductive WithUnit (τ : Type) | unit | value (t : τ)

structure Rules where
  permitBareUnit : Bool
  deriving DecidableEq

def historical : Option Rules := do
  let [val,slot,someTy,noTy,_,checkExpr,constructed,bare,lookup,proc,unit,wrong,_,bareDone] := Input.typing | none
  guard (val == "| Stmt_FunReturn(e, loc) ->" && slot == "let rty = (match Env.getReturnType env with" &&
    someTy == "| Some ty -> ty" && noTy == "| None    -> raise (InternalError \"Stmt_FunReturn\")" &&
    checkExpr == "let e' = check_expr env loc rty e in" && constructed == "Stmt_FunReturn(e', loc)" &&
    bare == "| Stmt_ProcReturn(loc) ->" && lookup == "(match Env.getReturnType env with" && proc == "| None -> ()" &&
    wrong == "| _ -> raise (InternalError \"return type should be None\")" && bareDone == "Stmt_ProcReturn(loc)")
  return ⟨unit == "| Some (Type_Tuple []) -> ()"⟩

def published : Option Rules := do
  guard (Input.publishedTypes.contains "b := (tenv.static_envs_L.local_return_type = none) <=> (e_opt = none);" &&
    Input.publishedTypes.contains "TypeError(TE_BSPD);" && Input.publishedTypes.contains "s = S_Return(none);" &&
    Input.publishedTypes.contains "tenv.static_envs_L.local_return_type = none;" &&
    Input.publishedTypes.contains "(S_Return(none), tenv, empty_set);" && Input.publishedTypes.contains "s =: S_Return(some(e));" &&
    Input.publishedTypes.contains "tenv.static_envs_L.local_return_type =: some(t);" &&
    Input.publishedTypes.contains "annotate_expr(tenv, e) -> (t_e', e', ses);" &&
    Input.publishedTypes.contains "check_type_satisfies(tenv, t_e', t) -> True;" &&
    Input.publishedTypes.contains "(S_Return(some(e')), tenv, ses);")
  return ⟨false⟩

theorem source_rules : historical = some ⟨true⟩ ∧ published = some ⟨false⟩ := by decide +kernel

/-- A `some` expression contains the returned expression including tuples. An
 expression service reports type compatibility and delivers its transformed AST
 and effects. Neither of the outer return checkers re-evaluates the expression. -/
def check (r : Rules) (annotate : WithUnit τ → ε → Option α) : Target τ → Option ε → Option (Option α)
  | .procedure,none => some none
  | .unit,none => if r.permitBareUnit then some none else none
  | .value _,none | .procedure,some _ => none
  | .unit,some e => (annotate .unit e).map some
  | .value t,some e => (annotate (.value t) e).map some

def compatible : Target τ → Option ε → Prop
  | .unit,none => False
  | _,_ => True

theorem partition (t : Target τ) (rhs : Option ε) (annotate : WithUnit τ → ε → Option α) :
    (historical.bind (fun r => check r annotate t rhs) = published.bind (fun r => check r annotate t rhs)) ↔ compatible t rhs := by
  cases t <;> cases rhs <;> simp [source_rules.1,source_rules.2,check,compatible]

theorem typed_empty_tuple (annotate : WithUnit τ → ε → Option α) :
    historical.bind (fun r => check r annotate .unit none) = some none ∧
    published.bind (fun r => check r annotate .unit none) = none := by simp [source_rules.1,source_rules.2,check]

end EarlyReturn.Typing

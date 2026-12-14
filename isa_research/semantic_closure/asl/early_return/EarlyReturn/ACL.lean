import EarlyReturn.Behavior
import ASLLang.ClauseSource

namespace EarlyReturn.ACL
open BinaryLCM.LanguageReference.Lisp
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def clause : Option (List String) := do
  let [(_,tree)] := (← stmtCases).filter (·.1 == ":s_return") | none
  flatten tree

def selected := ("( b* ( ( ( unless s.expr ) ( evo_normal ( returning nil ( env->global env ) ) ) ) ( x ( expr->desc s.expr ) ) ) ( expr_desc-case x :e_tuple ( b* ( ( ( evoo ( exprlist_result xr ) ) ( eval_expr_list env x.exprs ) ) ) ( evo_normal ( returning ( list ( v_array xr.val ) ) ( env->global xr.env ) ) ) ) :otherwise ( b* ( ( ( evoo ( expr_result xr ) ) ( eval_expr env s.expr ) ) ) ( evo_normal ( returning ( list xr.val ) ( env->global xr.env ) ) ) ) ) )".toList.splitOn ' ').map String.ofList

theorem loaded : clause = some selected := by decide +kernel

/-- ACL2 keeps only the global environment on an ordinary return. A syntactic
 tuple becomes one array value; scalar expressions already yielding arrays also
 produce one value. -/
def execute (eval : ε → σ → Result σ χ (Value α)) (global : σ → γ) (s : σ) (term : Term ε) :
    Option (Result γ χ (List (Value α))) := do
  guard ((← clause) == selected)
  match term with
  | .bare => return .ok (global s) []
  | .single e => return match eval e s with
    | .ok t v => .ok (global t) [v] | .stop t e => .stop (global t) e
  | .tuple es => return match legacyList eval es s with
    | .ok t vs => .ok (global t) [.tuple vs] | .stop t e => .stop (global t) e

def pack (global : σ → γ) (term : Term ε) : Result σ χ (List (Value α)) → Result γ χ (List (Value α))
  | .stop t e => .stop (global t) e
  | .ok t vs => .ok (global t) (match term with | .tuple _ => [.tuple vs] | _ => vs)

theorem sequential (eval : ε → σ → Result σ χ (Value α)) (global : σ → γ) (s : σ) (term : Term ε) :
    execute eval global s term = (interpreted eval s term).map (pack global term) := by
  cases term with
  | bare => simp [execute,guard,loaded,interpreted,bindings.1,original,legacy,observe,pack]
  | single e => cases h : eval e s <;> simp [execute,guard,loaded,interpreted,bindings.1,original,legacy,observe,pack,h,Result.bind]
  | tuple es => cases h : legacyList eval es s <;> simp [execute,guard,loaded,interpreted,bindings.1,original,legacy,observe,pack,h,Result.bind]

theorem tuple_disagreement (v w : Value α) : [Value.tuple [v,w]] ≠ [v,w] := by
  intro h; have bad := congrArg List.length h; simp at bad

end EarlyReturn.ACL

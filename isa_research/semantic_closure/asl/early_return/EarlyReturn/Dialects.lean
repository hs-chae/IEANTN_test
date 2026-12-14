import EarlyReturn.Typing

namespace EarlyReturn.Dialects
open Typing

def slots : Option (Target Unit × Target Unit) := do
  guard (Input.functionHeader == ["| ty qualident ( formal1 , .. , formaln ) opt_indented_block   :: :: FunDefn"] &&
    Input.tupleType == ["| ( ty1 , .. , tyn )              :: :: Tuple"] &&
    Input.emptyFunction.contains "LPAREN; RPAREN; name=qualident; args=pared(clist(formal)); body=indented_block;" &&
    Input.emptyFunction.contains "{ make_func name args None (SB_ASL body) }" &&
    Input.makeFunction.contains "match return_type with | Some _ -> ST_Function | None -> ST_Procedure")
  return (.unit,.procedure)

theorem parsed : slots = some (.unit,.procedure) := by rfl

/-- On a common typed FUNCTION slot the checkers differ. For the literal ASL0
 header `() UnitBare()` each native parser chooses its own slot, and both
 checkers admit the statement. The runtime function/procedure boundaries differ. -/
theorem literal_bare (a : WithUnit Unit → ε → Option α) (s : σ) :
    (slots.bind fun p => historical.bind fun r => check r a p.1 none) = some none ∧
    (slots.bind fun p => published.bind fun r => check r a p.2 none) = some none ∧
    (call (α := α) (χ := χ) .function (.ok s (.returned none))) = some (.ok s (.escaped none)) ∧
    (call (α := α) (χ := χ) .procedure (.ok s (.returned none))) = some (.ok s .unit) := by
  simp [parsed,source_rules.1,source_rules.2,check,call,boundary_loaded,catchReturn]

def grouped : Bool := Input.parentheses.contains "| ( expr )                                   ::   :: Parens" &&
  Input.parenthesesType.contains "(Expr_Parens(e'), ty)" && Input.publishedParens.contains "| pared(expr)" &&
  Input.publishedParens.contains "| ~=pared(nnclist(expr));                       < AST.E_Tuple     >"

theorem grouped_parsers : grouped = true := by decide +kernel

theorem grouped_pair (a b : Value α) :
    (if grouped then [Value.tuple [a,b]] else [a,b]) ≠ [a,b] := by
  rw [grouped_parsers]; simp only [ite_true]; intro h; have := congrArg List.length h; simp at this

end EarlyReturn.Dialects

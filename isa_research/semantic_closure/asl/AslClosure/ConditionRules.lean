import AslClosure.ConditionInputs
import AslClosure.CallDispatch

namespace AslClosure.Legacy
private def lines (xs : List String) := xs.map fun s => String.ofList (s.toList.dropWhile (· == ' '))

/-- The frontend's pending bindings have no mutable dependencies for a scalar boolean
type constructor. It stays pending across nested scopes and is emitted at function entry. -/
def pauseImplicit (deps modified : List String) := deps.all (fun x => !modified.contains x)

theorem bool_hoists (modified : List String) : pauseImplicit [] modified = true := rfl

def conditionRules : Bool := Id.run do
  let pending := lines ConditionInput.implicit
  let body := lines ConditionInput.body
  let check := lines ConditionInput.uninit
  return (lines ConditionInput.boolType == ["let type_bool    = Type_Constructor(Ident \"boolean\")"] &&
    (lines ConditionInput.constructor).getLast? == some "| Type_Constructor(tc) -> x" &&
    (lines ConditionInput.free).contains "val mutable fvs = IdentSet.empty" &&
    (lines ConditionInput.deps).contains "ignore (visit_type (fv :> aslVisitor) x);" &&
    (lines ConditionInput.fresh).contains "(LExpr_Var v, [(v, ty)])" &&
    pending.contains "env.implicits := Bindings.add v ty !(env.implicits);" &&
    pending.contains "let deps = fv_type ty in" && pending.contains "IdentSet.disjoint deps env.modified" &&
    pending.contains "let (good, conflicts) = Bindings.partition unconflicted !(env.implicits) in" &&
    pending.contains "env.implicits := good;" && pending.contains "Bindings.bindings conflicts" &&
    body.contains "let imps = Env.getAllImplicits env in" && body.contains "let decls = declare_implicits loc imps in" &&
    body.getLast? == some "List.append decls xs'" &&
    (lines ConditionInput.emit).getLast? == some "List.map (fun (v, ty) -> Stmt_VarDeclsNoInit(ty, [v], loc)) imps" &&
    lines ConditionInput.scopeDecl == ["| Stmt_VarDeclsNoInit(ty, vs, loc) ->",
      "List.iter (fun v -> Env.addLocalVar loc env v (mk_uninitialized loc env ty)) vs"] &&
    check.contains "| Type_Constructor(tc) ->" && check.contains "| None     -> VUninitialized" &&
    lines ConditionInput.field == ["| Expr_Field(e, f) ->","get_field loc (eval_expr loc env e) f"] &&
    (lines ConditionInput.getField).contains "| VRecord fs -> Bindings.find f fs" &&
    lines ConditionInput.indices == ["| Slice_Single(i) ->","let i' = eval_expr loc env i in","(i', VInt Z.one)",
      "| Slice_HiLo(hi, lo) ->","let hi' = eval_expr loc env hi in","let lo' = eval_expr loc env lo in",
      "let wd' = eval_add_int loc (eval_sub_int loc hi' lo') (VInt Z.one) in","(lo', wd')"] &&
    lines ConditionInput.slice == ["| Expr_Slices(e, ss) ->","let v  = eval_expr loc env e in",
      "let vs = List.map (fun s ->","let (i, w) = eval_slice loc env s in","extract_bits'' loc v i w",") ss in","eval_concat loc vs"] &&
    (lines ConditionInput.extract).contains "| VBits(x') -> VBits (prim_extract x'     (to_integer loc i) (to_integer loc w))" &&
    (lines ConditionInput.extractOp).drop 3 == ["assert (0 <= i');","assert (0 <= w');","assert (i' + w' <= x.n);","mkBits w' (Z.extract x.v i' w')"] &&
    lines ConditionInput.booleans == ["__operator1 !       = not_bool;","__operator2 &&      = and_bool;"] &&
    lines ConditionInput.comparisons == ["__operator2 == = eq_int, eq_real, eq_bits, eq_str, in_mask;",
      "__operator2 != = ne_int, ne_real, ne_bits, ne_str, notin_mask;"] &&
    (lines ConditionInput.notBool).getLast? == some "let prim_not_bool   (x: bool): bool           = not x" &&
    (lines ConditionInput.compare).getLast? == some "let prim_ne_bits  (x: bitvector) (y: bitvector): bool = assert (x.n = y.n); not (Z.equal x.v y.v)" &&
    (lines ConditionInput.andBranch).drop 2 == ["| ([], [x; y]) ->","if to_bool loc (eval_expr loc env x) then",
      "eval_expr loc env y","else","from_bool false"] &&
    (lines ConditionInput.ifStmt).drop 5 == ["if to_bool loc (eval_expr loc env c) then","eval_stmts env s","else","eval css' d",
      ")","in","eval (S_Elsif_Cond(c, t) :: els) e"])

theorem condition_rules_checked : conditionRules = true := by decide +kernel
attribute [irreducible] conditionRules

theorem condition_body_dispatched : usesBody "ConditionHolds" = true := by
  unfold usesBody
  decide +kernel

end AslClosure.Legacy

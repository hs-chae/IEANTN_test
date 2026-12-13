import AslClosure.Interpreter

namespace AslClosure.Legacy
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def trimLine (s : String) := String.ofList (s.toList.dropWhile (· == ' '))

/-- The actual complete table of physical lines must equal the certified first-discriminator
rows. Blank lines and the two literal standalone comments are the only discarded entries. -/
def primitiveNames : Option (List String) := do
  let header :: scrutinee :: body := Input.primDispatch | none
  guard (header == "let eval_prim (f: string) (tvs: value list) (vs: value list): value option =" &&
    scrutinee == "    ( match (f, tvs, vs) with")
  let "    )" :: "    | _ -> None" :: "    (* No function matches *)" :: rows := body.reverse | none
  let clauses := rows.reverse.filter fun l => !l.isEmpty && l != "    (* The remaining primops all have side effects *)"
  guard (clauses == Input.clauses.map Input.DispatchRow.raw)
  return Input.clauses.map Input.DispatchRow.key

/-- Select only the three outer OCaml conditionals preceding ordinary argument evaluation.
The unselected inner branches belong to short-circuit Boolean operators. -/
private def specialDispatch : Bool :=
  (Input.specialHeads.filter (fun l => l.startsWith "    | " ||
    l.startsWith "            if " || l.startsWith "            end else if ")).map trimLine ==
    ["| Expr_TApply(f, tes, es) ->","if name_of_FIdent f = \"and_bool\" then begin",
     "end else if name_of_FIdent f = \"or_bool\" then begin",
     "end else if name_of_FIdent f = \"implies_bool\" then begin"]

private def functionReturn : Bool :=
  Input.valueResult.map trimLine == [
    "and eval_funcall (loc: l) (env: Env.t) (f: ident) (tvs: value list) (vs: value list): value =",
    "(try","eval_call loc env f tvs vs;","raise (EvalError (loc, \"no return statement\"))",
    "with","| Return (Some v) -> v","| Throw (l, ex) -> raise (Throw (l, ex))",")"] &&
  ((Input.primGate.take 3 ++ (Input.primGate.drop 9).take 3 ++ Input.primGate.drop 17).map trimLine ==
    ["and eval_call (loc: l) (env: Env.t) (f: ident) (tvs: value list) (vs: value list): unit =",
     "(match eval_prim (name_of_FIdent f) tvs vs with","| Some r ->", "raise (Return (Some r))",
     "| None ->","begin","end;","let (targs, args, loc, b) = Env.getFun loc env f in"])

private def ordinaryCall : Bool :=
  specialDispatch && functionReturn &&
  Input.args.map trimLine == ["let rec eval_exprs (loc: l) (env: Env.t) (xs: AST.expr list): value list =",
    "List.map (eval_expr loc env) xs"] &&
  Input.normalApp.map trimLine == ["end else begin","let tvs = eval_exprs loc env tes in",
    "let vs  = eval_exprs loc env es in","eval_funcall loc env f tvs vs","end"] &&
  Input.getFun.map trimLine == ["let getFun (loc: l) (env: t) (x: ident): (ident list * ident list * AST.l * stmt list) =",
    "(match Bindings.find_opt x env.functions with","| Some def -> def",
    "| None     -> raise (EvalError (loc, \"getFun \" ^ pprint_ident x))",")"]

def usesBody (name : String) : Bool :=
  ordinaryCall && !["and_bool","or_bool","implies_bool"].contains name &&
  (primitiveNames.any fun names => !names.contains name)

theorem body_dispatch : usesBody "DecodeShift" = true ∧ usesBody "DecodeRegExtend" = true := by
  decide +kernel
attribute [irreducible] usesBody

end AslClosure.Legacy

import AslClosure.HelperInputs
import ASL.Lexer

namespace AslClosure.Legacy
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private def clean (s : List String) := s.map (fun l => String.ofList (l.toList.dropWhile (· == ' ')))

structure Rules where
  localsFirst : Bool
  matchedTakesBody : Bool
  returnEscapes : Bool
  deriving DecidableEq, BEq

private def nest (lines : List String) (top : Bool) : Bool := Id.run do
  let head := "let " ++ (if top then "nestTop" else "nest") ++ " (k: t -> 'a) (parent: t): 'a ="
  let shared := ["decoders","instructions","functions","enums","enumEqs","enumNeqs","records",
    "typedefs","globals","constants","impdefs"]
  let parts := (lines.map fun l => String.ofList (l.toList.filter (!·.isWhitespace)))
  let compact := fun (s : String) => String.ofList (s.toList.filter (!·.isWhitespace))
  let locals := if top then "locals=[empty_scope()];(*onlychange*)" else
    "locals=empty_scope()::parent.locals;(*onlychange*)"
  return parts == [compact head,"letchild={"] ++
    (shared.map fun s => s ++ "=parent." ++ s ++ ";") ++ [locals,"}in","kchild"]

private def scopeRule : Option Bool := do
  guard (clean Input.readVar == ["let getVar (loc: l) (env: t) (x: ident): value =",
    "(match findScope env x with","| Some bs -> get_scope x bs",
    "| None    -> raise (EvalError (loc, \"getVar: \" ^ pprint_ident x))",")"])
  let [head,recHead,match_,cons,priority,nil_,global,constant,miss,close,in_,start] := clean Input.findScope | none
  guard (head == "let findScope (env: t) (x: ident): scope option =" &&
    recHead == "let rec search (bss : scope list): scope option =" && match_ == "(match bss with" &&
    cons == "| (bs :: bss') ->" && nil_ == "| [] ->" &&
    global == "if mem_scope x env.globals then Some env.globals" &&
    constant == "else if mem_scope x env.constants then Some env.constants" && miss == "else None" &&
    close == ")" && in_ == "in" && start == "search env.locals")
  if priority == "if mem_scope x bs then Some bs else search bss'" then return true
  none

private def caseRule : Option Bool := do
  let lines := clean Input.caseStmt
  guard (lines.take 11 == ["| Stmt_Case(e, alts, odefault, loc) ->","let rec eval v alts =",
    "(match alts with","| [] ->","(match odefault with",
    "| None -> raise (EvalError (loc, \"unmatched case\"))","| Some s -> eval_stmts env s",")",
    "| (Alt_Alt(ps, oc, s) :: alts') ->","if List.exists (eval_pattern loc env v) ps && from_option",
    "(map_option (to_bool loc) (map_option (eval_expr loc env) oc)) (fun _ -> true) then"])
  let [yes,else_,no,close,in_,start] := lines.drop 11 | none
  guard (else_ == "else" && close == ")" && in_ == "in" && start == "eval (eval_expr loc env e) alts")
  if yes == "eval_stmts env s" && no == "eval v alts'" then return true
  if yes == "eval v alts'" && no == "eval_stmts env s" then return false
  none

def readRules : Option Rules := do
  guard (nest Input.localNest false && nest Input.topNest true &&
    clean Input.unpred == ["| Stmt_Unpred(loc) ->","raise (Throw (loc, Exc_Unpredictable))"])
  guard (clean Input.exprVar == ["| Expr_Var(v) ->","Env.getVar loc env v"] &&
    clean Input.lhsVar == ["| LExpr_Var(v) ->","Env.setVar loc env v r"] &&
    clean Input.literalPat == ["| Pat_LitBits(l) -> eval_eq_bits loc v (from_bitsLit l)"] &&
    clean Input.eqBits == ["let eval_eq_bits (loc: AST.l) (x: value) (y: value): bool =",
      "prim_eq_bits (to_bits loc x) (to_bits loc y)"] &&
    clean Input.compareBits ==
      ["let prim_eq_bits  (x: bitvector) (y: bitvector): bool = assert (x.n = y.n); Z.equal x.v y.v"])
  guard (clean Input.stmtBlock == ["and eval_stmts (env: Env.t) (xs: AST.stmt list): unit =",
    "Env.nest (fun env' -> List.iter (eval_stmt env') xs) env"] &&
    clean Input.initialized == ["| Stmt_VarDecl(ty, v, i, loc) ->","let i' = eval_expr loc env i in",
      "Env.addLocalVar loc env v i'"] &&
    clean Input.assignment == ["| Stmt_Assign(l, r, loc) ->","let r' = eval_expr loc env r in",
      "eval_lexpr loc env l r'"])
  guard (clean Input.declare == ["let addLocalVar (loc: l) (env: t) (x: ident) (v: value): unit =",
    "if !trace_write then Printf.printf \"TRACE: fresh %s = %s\\n\" (pprint_ident x) (pp_value v);",
    "(match env.locals with","| (bs :: _) -> set_scope x v bs",
    "| []        -> raise (EvalError (loc, \"addLocalVar\"))",")"] &&
    clean Input.setVar == ["let setVar (loc: l) (env: t) (x: ident) (v: value): unit =",
    "if !trace_write then Printf.printf \"TRACE: write %s = %s\\n\" (pprint_ident x) (pp_value v);",
    "(match findScope env x with","| Some bs -> set_scope x v bs",
    "| None    -> raise (EvalError (loc, \"setVar \" ^ pprint_ident x))",")"])
  guard (clean Input.callBody == ["let (targs, args, loc, b) = Env.getFun loc env f in",
    "assert (List.length targs = List.length tvs);","assert (List.length args  = List.length vs);",
    "Env.nestTop (fun env' ->","List.iter2 (fun arg v -> Env.addLocalVar loc env' arg v) targs tvs;",
    "List.iter2 (fun arg v -> Env.addLocalVar loc env' arg v) args vs;","eval_stmts env' b",") env"])
  guard (clean Input.enumDecl == ["| Decl_Enum(qid, es, loc) ->",
    "let evs = if qid = Ident \"boolean\" then begin (* optimized special case *)",
    "[ (Ident \"FALSE\", VBool false); (Ident \"TRUE\", VBool true) ]","end else begin",
    "List.mapi (fun i e -> (e, VEnum (e, i))) es;","end","in",
    "List.iter (fun (e, v) -> Env.addGlobalConst env e v) evs;",
    "Env.addEnum env qid (List.map (fun (e, v) -> v) evs)"])
  let [head,eval_,exit] := clean Input.returnValue | none
  guard (head == "| Stmt_FunReturn(e, loc) ->" && eval_ == "let v = eval_expr loc env e in")
  let escapes ← if exit == "raise (Return (Some v))" then some true else none
  return ⟨← scopeRule,← caseRule,escapes⟩

def standard : Rules := ⟨true,true,true⟩
theorem read_checked : readRules = some standard := by decide +kernel
attribute [irreducible] readRules

inductive Value where
  | bits (width value : Nat)
  | enum (domain name : String) (ordinal : Nat)
  | bool (b : Bool)
  | uninitialized
  | recordBits (fields : List (String × (Nat × Nat)))
  deriving DecidableEq, Repr

inductive Ty | bits (width : Nat) | enum (domain : String) | bool deriving DecidableEq, Repr

def accepts : Ty → Value → Bool
  | .bits n,.bits m v => n == m && v < 2^m
  | .enum t,.enum t' _ _ => t == t'
  | .bool,.bool _ => true
  | _,_ => false

abbrev Scope := List (String × Value)
structure Env where
  locals : List Scope
  globals : Scope
  constants : Scope

def Env.find (r : Rules) (s : Env) (x : String) : Option Value :=
  let tables := if r.localsFirst then s.locals else s.locals.reverse
  (tables ++ [s.globals,s.constants]).findSome? (fun t => t.lookup x)

def Env.declare (s : Env) (x : String) (v : Value) : Option Env := do
  let h :: t := s.locals | none
  return {s with locals := ((x,v)::h)::t}

def writeScopes (x : String) (v : Value) : List Scope → Option (List Scope)
  | [] => none
  | h::t => if (h.lookup x).isSome then some (((x,v)::h)::t) else (writeScopes x v t).map (h::·)

def Env.assign (s : Env) (x : String) (v : Value) : Option Env := do
  if let some ls := writeScopes x v s.locals then return {s with locals := ls}
  if (s.globals.lookup x).isSome then return {s with globals := (x,v)::s.globals}
  if (s.constants.lookup x).isSome then return {s with constants := (x,v)::s.constants}
  none

inductive Expr
  | var (x : String) | lit (v : Value)
  | field (base : Expr) (name : String) | slice (base : Expr) (high low : Nat)
  | eqBits (unequal : Bool) (left right : Expr)
  | boolNot (a : Expr) | boolAnd (left right : Expr)
  deriving Repr

def Expr.eval (r : Rules) (s : Env) : Expr → Option Value
  | .var x => s.find r x | .lit v => some v
  | .field base key => do
    let .recordBits fields ← base.eval r s | none
    let (w,n) ← fields.lookup key
    return .bits w n
  | .slice base high low => do
    let .bits w n ← base.eval r s | none
    guard (low ≤ high && high < w)
    let k := high + 1 - low
    return .bits k (n / 2^low % 2^k)
  | .eqBits unequal left right => do
    let .bits w n ← left.eval r s | none
    let .bits w' n' ← right.eval r s | none
    guard (w == w')
    return .bool ((n == n') != unequal)
  | .boolNot a => do
    let .bool b ← a.eval r s | none
    return .bool (!b)
  | .boolAnd left right => do
    let .bool b ← left.eval r s | none
    if b then right.eval r s else return .bool false

mutual
inductive Stmt
  | skip | unmatched | unpred | ret (v : Expr) | decl (t : Ty) (x : String) (v : Expr)
  | set (x : String) (v : Expr) | seq (left right : Stmt)
  | declareBool (x : String)
  | branch (test : Expr) (yes no : Stmt)
  | block (body : Stmt) | onCase (selector : Expr) (arms : Arms)
inductive Arms
  | none | otherwise (body : Stmt)
  | arm (width literal : Nat) (guard_ : Option Expr) (body : Stmt) (tail : Arms)

end

inductive Outcome | next (s : Env) | returned (s : Env) (v : Value) | fault (s : Env) | thrownUnpredictable (s : Env)

def exitScope : Outcome → Outcome
  | .next s => .next {s with locals := s.locals.tail}
  | .returned s v => .returned {s with locals := s.locals.tail} v
  | .fault s => .fault {s with locals := s.locals.tail}
  | .thrownUnpredictable s => .thrownUnpredictable {s with locals := s.locals.tail}

def child (s : Env) := {s with locals := []::s.locals}

mutual
def run (r : Rules) (s : Env) : Stmt → Outcome
  | .skip => .next s | .unmatched => .fault s | .unpred => .thrownUnpredictable s
  | .ret e => match e.eval r s with
    | some v => if r.returnEscapes then .returned s v else .next s
    | none => .fault s
  | .decl t x e => match e.eval r s with
    | some v => if accepts t v then ((s.declare x v).map Outcome.next).getD (.fault s) else .fault s
    | none => .fault s
  | .set x e => ((e.eval r s).bind (s.assign x) |>.map Outcome.next).getD (.fault s)
  | .seq p q => match run r s p with
    | .next t => run r t q | t => t
  | .declareBool x => ((s.declare x .uninitialized).map Outcome.next).getD (.fault s)
  | .branch e yes no => match e.eval r s with
    | some (.bool true) => exitScope (run r (child s) yes)
    | some (.bool false) => exitScope (run r (child s) no)
    | _ => .fault s
  | .block p => exitScope (run r (child s) p)
  | .onCase e arms => match e.eval r s with | some v => select r s v arms | none => .fault s

def select (r : Rules) (s : Env) (v : Value) : Arms → Outcome
  | .none => .fault s
  | .otherwise p => exitScope (run r (child s) p)
  | .arm w n guard_ p tail => match v with
    | .bits width val => if w != width then .fault s else
        let match_ := n == val
        let test : Option Bool := if !match_ then some false else
          match guard_ with
          | none => some true
          | some e => do
            let .bool b ← e.eval r s | none
            return b
        match test with
        | none => .fault s
        | some b => if b == r.matchedTakesBody then exitScope (run r (child s) p)
          else select r s v tail
    | _ => .fault s
end

theorem return_stops (s : Env) (p q : Stmt) (t : Env) (v : Value)
    (h : run standard s p = .returned t v) : run standard s (.seq p q) = .returned t v := by
  rw [run,h]

theorem next_threads (s t : Env) (p q : Stmt) (h : run standard s p = .next t) :
    run standard s (.seq p q) = run standard t q := by rw [run,h]

theorem throw_stops (s t : Env) (p q : Stmt) (h : run standard s p = .thrownUnpredictable t) :
    run standard s (.seq p q) = .thrownUnpredictable t := by rw [run,h]

theorem assign_outer (s : Env) (a b : Value) (x : String) :
    run standard {s with locals := [[(x,a)]]} (.block (.set x (.lit b))) =
      .next {s with locals := [[(x,b),(x,a)]]} := by
  simp [run,child,Expr.eval,Env.assign,writeScopes,exitScope]

end AslClosure.Legacy

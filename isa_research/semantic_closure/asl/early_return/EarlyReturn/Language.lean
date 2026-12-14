import EarlyReturn.Input

namespace EarlyReturn

inductive Spelling | bare | single | tuple deriving DecidableEq, Repr

structure LegacyRules where
  valueSignal : Bool
  bareSignal : Bool
  sequencesStop : Bool
  deriving DecidableEq

def readLegacy : Option LegacyRules := do
  guard (Input.grammar == ["| return expr ;                       ::   :: FunReturn {{ com function return }}",
    "| return ;                            ::   :: ProcReturn {{ com procedure return }}"])
  let [head,operand,signal,procedure,empty] := Input.statements | none
  guard (head == "| Stmt_FunReturn(e, loc) ->" && operand == "let v = eval_expr loc env e in" &&
    procedure == "| Stmt_ProcReturn(loc) ->" && Input.tuple == ["| Expr_Tuple(es) ->","let vs = List.map (eval_expr loc env) es in","VTuple vs"])
  guard (Input.protect.contains "| Return v -> raise (Return v)" &&
    Input.sequence == ["and eval_stmts (env: Env.t) (xs: AST.stmt list): unit =",
      "Env.nest (fun env' -> List.iter (eval_stmt env') xs) env"])
  return ⟨signal == "raise (Return (Some v))",empty == "raise (Return None)",true⟩

structure DDIRules where
  forms : List Spelling
  ordered : Bool
  stop : Bool
  deriving DecidableEq

def readDDI : Option DDIRules := do
  guard (Input.parser0 == ["| RETURN; ~=ioption(expr);                    < AST.S_Return >"])
  let [_,b,hb,_,rb,_,o,ho,eo,wo,write,order,_,ro,_,t,ht,et,wt,_,rt,_,_] := Input.published | none
  guard (b=="case none {" && hb=="s = S_Return(none);" && rb=="Returning((empty_list, empty_graph), env);" &&
    o=="case one {" && ho=="s =: S_Return(some(e));" && eo=="eval_expr(env, e) -> ResultExpr((v, g1), new_env);" &&
    wo=="wid := numbered_identifier(return_var_prefix, zero);" && write=="write_identifier(wid, v) -> g2;" &&
    order=="new_g := ordered_data(g1, g2);" && ro=="Returning((make_singleton_list(v), new_g), new_env);" &&
    t=="case tuple {" && ht=="s =: S_Return(some(E_Tuple(es)));" &&
    et=="eval_expr_list_m(env, es) -> ResultExprListM(ms, new_env);" && wt=="write_folder(ms) -> (vs, new_g);" &&
    rt=="Returning((vs, new_g), new_env);")
  guard (Input.seqReference == ["| S_Seq (s1, s2) ->","let*> env1 = eval_stmt env s1 in",
    "eval_stmt env1 s2 |: SemanticsRule.SSeq"] &&
    Input.bindContinue.contains "| Continuing env -> f env" && Input.bindContinue.contains "let ( let*> ) = bind_continue")
  return ⟨[.bare,.single,.tuple],Input.operandList.contains "eval_expr_list_m(env1, es1) -> ResultExprListM(vms1, new_env);" &&
    Input.returnWrites.contains "vs := match_cons(v, vs1);",Input.bindContinue.contains "| Returning _ as res -> return_normal res"⟩

def legacy : LegacyRules := ⟨true,true,true⟩
def ddi : DDIRules := ⟨[.bare,.single,.tuple],true,true⟩

theorem bindings : readLegacy = some legacy ∧ readDDI = some ddi := by decide +kernel

inductive Value (α : Type) | scalar (a : α) | tuple (xs : List (Value α))
inductive Term (ε : Type) | bare | single (operand : ε) | tuple (operands : List ε)
inductive Abrupt (χ : Type) | thrown (e : χ) | error (e : χ) | diverges
inductive Result (σ χ α : Type) | ok (state : σ) (value : α) | stop (state : σ) (reason : Abrupt χ)

def Result.bind (x : Result σ χ α) (k : σ → α → Result σ χ β) : Result σ χ β :=
  match x with | .ok s v => k s v | .stop s e => .stop s e

inductive Signal (α : Type) | next | returned (payload : Option (Value α))

/-- The pinned OCaml List.map runs the head before the tail. The store threaded
here can include an arbitrary event trace as well as local and global state. -/
def legacyList (eval : ε → σ → Result σ χ (Value α)) : List ε → σ → Result σ χ (List (Value α))
  | [],s => .ok s []
  | x::xs,s => (eval x s).bind fun t a => (legacyList eval xs t).bind fun u rest => .ok u (a::rest)

def original (r : LegacyRules) (eval : ε → σ → Result σ χ (Value α)) (s : σ) : Term ε → Result σ χ (Signal α)
  | .bare => .ok s (if r.bareSignal then .returned none else .next)
  | .single x => (eval x s).bind fun t v => .ok t (if r.valueSignal then .returned (some v) else .next)
  | .tuple xs => (legacyList eval xs s).bind fun t vs => .ok t (if r.valueSignal then .returned (some (.tuple vs)) else .next)

/-- Independent relational clauses from the EAC1 operand-list rule. Abrupt
operand evaluation retains the state and never enters the remaining suffix. -/
inductive OperandList (eval : ε → σ → Result σ χ (Value α)) : List ε → σ → Result σ χ (List (Value α)) → Prop
  | nil : OperandList eval [] s (.ok s [])
  | cons (head : eval x s = .ok t v) (tail : OperandList eval xs t (.ok u vs)) :
      OperandList eval (x::xs) s (.ok u (v::vs))
  | headStop (failure : eval x s = .stop t e) : OperandList eval (x::xs) s (.stop t e)
  | tailStop (head : eval x s = .ok t v) (failure : OperandList eval xs t (.stop u e)) :
      OperandList eval (x::xs) s (.stop u e)

theorem operands_iff (eval : ε → σ → Result σ χ (Value α)) (xs : List ε) (s : σ) (out) :
    OperandList eval xs s out ↔ legacyList eval xs s = out := by
  constructor
  · intro h; induction h with
    | nil => rfl
    | cons h _ ih | tailStop h _ ih => simp [legacyList,Result.bind,h,ih]
    | headStop h => simp [legacyList,Result.bind,h]
  · rintro rfl
    induction xs generalizing s with
    | nil => exact .nil
    | cons x xs ih =>
      cases h : eval x s with
      | stop t e => simpa [legacyList,Result.bind,h] using (OperandList.headStop (xs := xs) h)
      | ok t v =>
        have tail := ih t
        cases k : legacyList eval xs t with
        | stop u e => rw [k] at tail; simpa [legacyList,Result.bind,h,k] using (OperandList.tailStop h tail)
        | ok u vs => rw [k] at tail; simpa [legacyList,Result.bind,h,k] using (OperandList.cons h tail)

inductive Delivered (eval : ε → σ → Result σ χ (Value α)) : Term ε → σ → Result σ χ (List (Value α)) → Prop
  | bare : Delivered eval .bare s (.ok s [])
  | single (h : eval x s = .ok t v) : Delivered eval (.single x) s (.ok t [v])
  | singleStop (h : eval x s = .stop t e) : Delivered eval (.single x) s (.stop t e)
  | tuple (h : OperandList eval xs s out) : Delivered eval (.tuple xs) s out

def observe : Term ε → Result σ χ (Signal α) → Option (Result σ χ (List (Value α)))
  | _,.stop t e => some (.stop t e)
  | .bare,.ok s (.returned none) => some (.ok s [])
  | .single _,.ok s (.returned (some v)) => some (.ok s [v])
  | .tuple _,.ok s (.returned (some (.tuple vs))) => some (.ok s vs)
  | _,_ => none

/-- Arbitrary expression services, arbitrary tuple arities, and all abnormal
outcomes. A tuple-valued scalar expression stays one returned value. -/
theorem exact_return (eval : ε → σ → Result σ χ (Value α)) (term : Term ε) (s : σ) (out) :
    observe term (original legacy eval s term) = some out ↔ Delivered eval term s out := by
  cases term with
  | bare =>
    constructor
    · rintro ⟨⟩; exact .bare
    · intro h; cases h; rfl
  | single x =>
    cases hx : eval x s with
    | ok t v =>
      constructor
      · simp only [original,Result.bind,hx,legacy,ite_true,observe,Option.some.injEq]; rintro rfl; exact .single hx
      · intro h; cases h with
        | single a => rw [hx] at a; cases a; simp [original,hx,Result.bind,legacy,observe]
        | singleStop a => rw [hx] at a; cases a
    | stop t e =>
      constructor
      · simp only [original,Result.bind,hx,observe,Option.some.injEq]; rintro rfl; exact .singleStop hx
      · intro h; cases h with
        | single a => rw [hx] at a; cases a
        | singleStop a => rw [hx] at a; cases a; simp [original,hx,Result.bind,observe]
  | tuple xs =>
    have spec : Delivered eval (.tuple xs) s out ↔ legacyList eval xs s = out :=
      ⟨fun h => by cases h with | tuple h => exact (operands_iff ..).1 h,
       fun h => .tuple ((operands_iff ..).2 h)⟩
    rw [spec]
    cases hx : legacyList eval xs s <;> simp [original,hx,legacy,Result.bind,observe]

end EarlyReturn

import ASLLang.ArithmeticInputs

namespace BinaryLCM.LanguageReference.Arithmetic
open SExpr

inductive ZOp | add | sub | mul deriving BEq, DecidableEq, Repr
inductive Side | lhs | rhs deriving BEq, DecidableEq, Repr
inductive Cast | unsigned | signed deriving BEq, DecidableEq, Repr
structure ArithLaw where
  op : ZOp
  first : Side
  second : Side
  deriving BEq, DecidableEq, Repr
structure EqLaw where
  first : Side
  second : Side
  deriving BEq, DecidableEq, Repr
inductive Rounding | floor | ceil | truncate deriving BEq, DecidableEq, Repr
structure DivLaw where
  guardArg : Side
  numerator : Side
  denominator : Side
  deriving BEq, DecidableEq, Repr
structure Rules where
  plus : ArithLaw
  minus : ArithLaw
  times : ArithLaw
  divide : DivLaw
  roundDown : Rounding
  roundUp : Rounding
  equalInt : EqLaw
  equalBits : EqLaw
  highFirst : Bool
  uint : Cast
  sint : Cast
  thenFirst : Bool
  binLeft : Bool
  deriving BEq, DecidableEq, Repr

def Side.val (a b : α) : Side → α | .lhs => a | .rhs => b

def ArithLaw.eval (r : ArithLaw) (a b : Int) : Int :=
  let x := r.first.val a b
  let y := r.second.val a b
  match r.op with | .add => x + y | .sub => x - y | .mul => x * y

def EqLaw.eval (r : EqLaw) (a b : Int) : Bool := r.first.val a b == r.second.val a b

private def side : SExpr → Option Side | .a "v1.val" => some .lhs | .a "v2.val" => some .rhs | _ => none
private def zOp : String → Option ZOp | "+" => some .add | "-" => some .sub | "*" => some .mul | _ => none

private def intArm (rows : List SExpr) (op : String) : Option ArithLaw := do
  let [.l [.a "ev_normal", .l [.a "v_int", .l [.a f, x, y]]]] ←
      choose (.l [.a op,.a ":v_int",.a ":v_int"]) rows | none
  return ⟨← zOp f, ← side x, ← side y⟩

private def eqArm (rows : List SExpr) (bits : Bool) : Option EqLaw := do
  let ty := if bits then ":v_bitvector" else ":v_int"
  let result ← choose (.l [.a ":eq", .a ty, .a ty]) rows
  let rhs ← if bits then do
    let .a ":when" :: .l [.a "eql", .a "v1.len", .a "v2.len"] :: body := result | none
    pure body
  else pure result
  let [.l [.a "ev_normal", .l [.a "v_bool", .l [.a "eql", x, y]]]] := rhs | none
  return ⟨← side x, ← side y⟩

private def concatArm (rows : List SExpr) : Option Bool := do
  let [.l [.a "ev_normal", .l [.a "v_bitvector", .l [.a "+",.a "v1.len",.a "v2.len"],
      .l [.a "logapp", .a width, .a low, .a high]]]] ←
         choose (.l [.a ":bv_concat",.a ":v_bitvector",.a ":v_bitvector"]) rows | none
  if (width,low,high) == ("v2.len","v2.val","v1.val") then return true
  if (width,low,high) == ("v1.len","v1.val","v2.val") then return false
  none

private def primArm (rows : List SExpr) (name : String) : Option Cast := do
  let [.l [.a "ev_normal", .l [.a "list", .l [.a "v_int", formula]]]] ←
    choose (.l [.a ("\"" ++ name ++ "\""), .l [.a ":v_int"], .l [.a ":v_bitvector"]]) rows | none
  match formula with
  | .a "a0.val" => pure .unsigned
  | .l [.a "logext", .l [.a "acl2::pos-fix", .a "a0.len"], .a "a0.val"] => pure .signed
  | _ => none

private def divArm (rows : List SExpr) : Option DivLaw := do
  let [.a ":when", .l [.a "not", .l [.a "eql",g,.a "0"]],
    .l [.a "ev_normal", .l [.a "v_real",.l [.a "/",n,d]]]] ←
      choose (.l [.a ":rdiv",.a ":v_real",.a ":v_real"]) rows | none
  return ⟨← side g, ← side n, ← side d⟩

private def realArm (rows : List SExpr) : Option Unit := do
  let [.l [.a "ev_normal",.l [.a "list",.l [.a "v_real",.a "a0.val"]]]] ←
    choose (.l [.a "\"Real\"",.a "nil", .l [.a ":v_int"]]) rows | none
  return ()

private def roundArm (rows : List SExpr) (name : String) : Option Rounding := do
  let [.l [.a "ev_normal",.l [.a "list",.l [.a "v_int",.l [.a op,.a "a0.val",.a "1"]]]]] ←
    choose (.l [.a ("\"" ++ name ++ "\""),.a "nil",.l [.a ":v_real"]]) rows | none
  match op with | "floor" => some .floor | "ceiling" => some .ceil
                | "truncate" => some .truncate | _ => none

/-- Pure, normally typed fragment of the DDI0626 ECond and Binop rule.
    The side-effect graphs and environments are retained in validation of the
    input rule. The client observes pure operand values. -/
private def condRule (src : List String) : Option Bool := do
  let ls := src.map tokens
  let [header,ast,test,typed,select,next,graph,bar,result,close] := ls | none
  guard (header == ["case","ECond","{"] && ast == tokens "e =: E_Cond(e_cond, e1, e2);")
  guard (test == tokens "eval_expr(env, e_cond) -> ResultExpr((v_cond, g1), env1);")
  guard (typed == tokens "v_cond =: nvbool(b);")
  let ["e_next",":=","if_then_else(b,",first,second] := select | none
  guard (next == tokens "eval_expr(env1, e_next) -> ResultExpr((v, g2), new_env);")
  guard (graph == tokens "g := ordered_ctrl(g1, g2);" && bar == ["--"] && close == ["}"])
  guard (result == tokens "ResultExpr((v, g), new_env);")
  if (first,second) == ("e1,","e2);") then return true
  if (first,second) == ("e2,","e1);") then return false
  none

private def binRule (src : List String) : Option Bool := do
  let ls := src.map tokens
  let [header,ast,exclude,first,second,applyOp,graph,bar,result,close] := ls | none
  guard (header == ["case","Binop","{"] && ast == tokens "e =: E_Binop(op, e1, e2);")
  guard (exclude == tokens "op not_in make_set(BAND, BOR, IMPL);")
  guard (first == tokens "eval_expr(env, e1) -> ResultExpr((v1, g1), env1);")
  guard (second == tokens "eval_expr(env1, e2) -> ResultExpr((v2, g2), new_env);")
  let ["eval_binop(op,",argLeft,argRight,"->","v;"] := applyOp | none
  guard (graph == tokens "g := parallel(g1, g2);" && bar == ["--"] && close == ["}"])
  guard (result == tokens "ResultExpr((v, g), new_env);")
  if (argLeft,argRight) == ("v1,","v2)") then return true
  if (argLeft,argRight) == ("v2,","v1)") then return false
  none

def loadRules (bin prim : List SExpr.Chunk) (cond binary : List String) : Option Rules := do
  let [.l [.l [.a "op",.a "binop-p"],.l [.a "v1",.a "val-p"],.l [.a "v2",.a "val-p"]],
    .a ":returns",.l [.a "res",.a "val_result-p"],binBody] ← definition "eval_binop" bin | none
  let .l [.l [.a "binop-case",.a "op"],.l [.a "val-case",.a "v1"],.l [.a "val-case",.a "v2"]]
      :: rows ← app "fty::multicase" binBody | none
  let [.l [.l [.a "name",.a "identifier-p"],.l [.a "params",.a "vallist-p"],.l [.a "args",.a "vallist-p"]],
    .a ":short",.a _,.a ":long",.a _,.a ":returns",.l [.a "res",.a "vallist_result-p"],
    .a ":prepwork",.l _,primBody] ← definition "eval_primitive" prim | none
  let [.l [.l [.a "name",.l [.a "identifier-fix",.a "name"]]], branch] ← app "b*" primBody | none
  let .l [.l [.a "fty::case*-equal",.a "name"], .l [.l [.a "list",.a "val-case",.a "p0",.a "p1"],.a "params"],
    .l [.l [.a "list",.a "val-case",.a "a0",.a "a1",.a "a2"],.a "args"]] :: prows ← app "fty::multicase" branch | none
  realArm prows
  return ⟨← intArm rows ":add", ← intArm rows ":sub", ← intArm rows ":mul", ← divArm rows,
    ← roundArm prows "RoundDown", ← roundArm prows "RoundUp", ← eqArm rows false,
    ← eqArm rows true, ← concatArm rows, ← primArm prows "UInt", ← primArm prows "SInt",
    ← condRule cond, ← binRule binary⟩

def readRules := loadRules Input.binop Input.primitive Input.condRule Input.binRule

def expected : Rules := ⟨⟨.add,.lhs,.rhs⟩,⟨.sub,.lhs,.rhs⟩,⟨.mul,.lhs,.rhs⟩,⟨.rhs,.lhs,.rhs⟩,.floor,.ceil,⟨.lhs,.rhs⟩,⟨.lhs,.rhs⟩,
  true,.unsigned,.signed,true,true⟩

set_option maxRecDepth 64000
set_option maxHeartbeats 14000000
theorem source_checked : readRules = some expected := by rfl

/-- Absence of a selected rule is a build failure. There is no default rulebook. -/
def actualRules : Rules := readRules.get (source_checked ▸ rfl)

theorem actualRules_eq : actualRules = expected := by
  exact Option.some.inj ((Option.some_get _).trans source_checked)

attribute [irreducible] actualRules

end BinaryLCM.LanguageReference.Arithmetic

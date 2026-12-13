import AslClosure.Source
import ASLLang.ArithmeticDispatch
import ASLLang.ArithmeticRules

namespace AslClosure
open BinaryLCM.LanguageReference.Arithmetic
open SExpr

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

inductive Op | add | band | bor | bxor deriving Repr, DecidableEq, BEq
inductive Un | complement deriving Repr, DecidableEq, BEq

def Op.zarith : Op → String
  | .add => "Z.add" | .band => "Z.logand" | .bor => "Z.logor" | .bxor => "Z.logxor"
def Op.acl : Op → String
  | .add => "+" | .band => "logand" | .bor => "logior" | .bxor => "logxor"
def Op.nat : Op → Nat → Nat → Nat
  | .add => Nat.add | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => Nat.xor

structure Law where
  operation : Op
  checkWidth : Bool
  deriving Repr, DecidableEq, BEq

private def tokenRows (ss : List String) := ss.map SExpr.tokens
private def sourceRows (ss : List Source.Row) := ss.map Source.Row.words
private def hasLine (ss : List Source.Row) (s : String) := (sourceRows ss).contains (tokens s)

private def constructors : Bool :=
  let comment := "then (* workaround: ZArith library doesn't like zero-length extracts *)"
  sourceRows Source.constructor == tokenRows [
    "let mkBits (n: int) (v: bigint): bitvector = (","assert (n >= 0);",
    "if n = 0 " ++ comment,"{ n; v = Z.zero }","else","{ n; v = Z.extract v 0 n }",")"] &&
  sourceRows Source.constructor2 == tokenRows [
    "let mkBits2 (n1: int) (n2: int) (v: bigint): bitvector = (","assert (n1 = n2);",
    "assert (n1 >= 0);","if n1 = 0 " ++ comment,"{ n = n1; v = Z.zero }","else",
    "{ n = n1; v = Z.extract v 0 n1 }",")"]

private def callReturns : Bool :=
  let expected := ["and eval_call (loc: l) (env: Env.t) (f: ident) (tvs: value list) (vs: value list): unit =",
    "(match eval_prim (name_of_FIdent f) tvs vs with","| Some r ->",
    "if !trace_primop then begin","Printf.printf \"TRACE primop: %s \" (pprint_ident f);",
    "List.iter (fun v -> Printf.printf \" [%s]\" (pp_value v)) tvs;",
    "List.iter (fun v -> Printf.printf \" %s\" (pp_value v)) vs;",
    "Printf.printf \" --> %s\\n\" (pp_value r);","end;","raise (Return (Some r))","| None ->"]
  (tokenRows Input.evalCall).take expected.length == tokenRows expected &&
  sourceRows Source.functionCall == tokenRows [
    "and eval_funcall (loc: l) (env: Env.t) (f: ident) (tvs: value list) (vs: value list): value =",
    "(try","eval_call loc env f tvs vs;","raise (EvalError (loc, \"no return statement\"))",
    "with","| Return (Some v) -> v","| Throw (l, ex) -> raise (Throw (l, ex))",")"]

/-- Reject a shadowing catch-all or same-name earlier dispatch row. -/
private def reaches (key : String) (row : String) : Bool := Id.run do
  let head :: scrut :: rows := sourceRows Source.dispatch | return false
  let discriminator := "(\"" ++ key ++ "\","
  for line in rows do
    let "|" :: disc :: _ := line | return false
    if disc == discriminator then
      return head == tokens "let eval_prim (f: string) (tvs: value list) (vs: value list): value option =" &&
        scrut == tokens "( match (f, tvs, vs) with" && line == tokens row
    unless disc.startsWith "(\"" && disc.endsWith "\"," do return false
  return false

private def legacyBinary (key spelling : String) (plus : Bool) : Option Law := do
  guard (hasLine Source.prelude ("__builtin bits(N) " ++ key ++ "(bits(N) x, bits(N) y);"))
  guard (hasLine Source.prelude ("__operator2 " ++ spelling ++ " = " ++
    (if plus then "add_int, add_real, add_bits, add_bits_int;" else key ++ ";")))
  guard (reaches key ("| (\"" ++ key ++ "\", [VInt n], [VBits x; VBits y ]) -> Some (VBits (prim_" ++ key ++ " x y))"))
  let start := "let prim_" ++ key ++ " (x: bitvector) (y: bitvector): bitvector = "
  let candidates := [Op.add,.band,.bor,.bxor].flatMap fun op =>
    [true,false].map fun checked => Law.mk op checked
  let [law] := candidates.filter (fun law => hasLine Source.primitive
    (start ++ (if law.checkWidth then "mkBits2 x.n y.n" else "mkBits x.n") ++
    " (" ++ law.operation.zarith ++ " x.v y.v)")) | none
  return law

private def legacyNot : Option Un := do
  guard (hasLine Source.prelude "__builtin bits(N) not_bits(bits(N) x);" &&
    hasLine Source.prelude "__operator1 NOT = not_bits;" &&
    reaches "not_bits" "| (\"not_bits\", [VInt n], [VBits x ]) -> Some (VBits (prim_not_bits x))" &&
    hasLine Source.primitive "let prim_not_bits (x: bitvector): bitvector = mkBits x.n (Z.lognot x.v)")
  return .complement

private def mixedPlus : Bool :=
  hasLine Source.prelude "__builtin bits(N) cvt_int_bits(integer x, integer N);" &&
  ((sourceRows Source.prelude).zip (sourceRows Source.prelude).tail).contains
    (tokens "bits(N) add_bits_int(bits(N) x, integer y)",
     tokens "return add_bits(x, cvt_int_bits(y, N));") &&
  reaches "cvt_int_bits" "| (\"cvt_int_bits\", [_ ], [VInt x; VInt n ]) -> Some (VBits (prim_cvt_int_bits n x))" &&
  sourceRows Source.intCast == tokenRows ["let prim_cvt_int_bits (n: bigint) (i: bigint): bitvector = (",
    "assert (Z.geq n Z.zero);","let n' = Z.to_int n in","{ n = n'; v = Z.extract i 0 n' }",")"]

private def aclBinary (rows : List SExpr) (key : String) : Option Law := do
  let [.a ":when", .l [.a "eql", .a "v1.len", .a "v2.len"],
       .l [.a "ev_normal", .l [.a ctor, .a "v1.len", .l [.a op,.a "v1.val",.a "v2.val"]]]] ←
       choose (.l [.a key,.a ":v_bitvector",.a ":v_bitvector"]) rows | none
  let [operator] := [Op.add,.band,.bor,.bxor].filter (fun o => o.acl == op) | none
  guard (ctor == (if operator == .add then "v_bitvector*" else "v_bitvector"))
  return ⟨operator,true⟩

structure Operators where
  add : Law
  band : Law
  bor : Law
  bxor : Law
  deriving Repr, DecidableEq, BEq

def legacyRules : Option (Operators × Un) := do
  guard (constructors && callReturns && mixedPlus)
  let binary := Operators.mk (← legacyBinary "add_bits" "+" true) (← legacyBinary "and_bits" "AND" false)
    (← legacyBinary "or_bits" "OR" false) (← legacyBinary "eor_bits" "EOR" false)
  return (binary,← legacyNot)

def aclRules : Option Operators := do
  let [.l [.l [.a "op",.a "binop-p"],.l [.a "v1",.a "val-p"],.l [.a "v2",.a "val-p"]],
    .a ":returns",.l [.a "res",.a "val_result-p"],body] ← definition "eval_binop" Input.binop | none
  let .l [.l [.a "binop-case",.a "op"],.l [.a "val-case",.a "v1"],.l [.a "val-case",.a "v2"]] :: rows ←
    app "fty::multicase" body | none
  return ⟨← aclBinary rows ":add", ← aclBinary rows ":and", ← aclBinary rows ":or", ← aclBinary rows ":xor"⟩

def laws (width : Bool) : Operators := ⟨⟨.add,true⟩,⟨.band,width⟩,⟨.bor,width⟩,⟨.bxor,width⟩⟩
theorem legacy_read : legacyRules = some (laws false,.complement) := by decide +kernel
theorem acl_read : aclRules = some (laws true) := by rfl

attribute [irreducible] legacyRules aclRules

/-- Low n bits of the unbounded integer result. Zero width produces zero. -/
def Law.run (law : Law) (x : BitVec n) (y : BitVec m) : Option (BitVec n) := do
  guard (!law.checkWidth || n == m)
  return BitVec.ofNat n (law.operation.nat x.toNat y.toNat)

def Operators.get (ops : Operators) : Op → Law
  | .add => ops.add | .band => ops.band | .bor => ops.bor | .bxor => ops.bxor

def historical (op : Op) (x : BitVec n) (y : BitVec m) := do
  let (d,_) ← legacyRules
  (d.get op).run x y

def acl2 (op : Op) (x : BitVec n) (y : BitVec m) := do
  let d ← aclRules
  (d.get op).run x y

theorem typed_binary (op : Op) (x y : BitVec n) : historical op x y = acl2 op x y := by
  rw [historical,acl2,legacy_read,acl_read]
  cases op <;> simp [Law.run,laws,Operators.get]

theorem unequal_width (x : BitVec n) (y : BitVec m) (h : n ≠ m) :
    historical .bor x y = some (BitVec.ofNat n (x.toNat ||| y.toNat)) ∧ acl2 .bor x y = none := by
  simp [historical,acl2,legacy_read,acl_read,laws,Operators.get,Law.run,h,Op.nat,guard]

/-- The well-typed path returns a value in both references. -/
def applyBinary (op : Op) (x y : BitVec n) : BitVec n := (historical op x y).getD 0

def applyNot (x : BitVec n) : BitVec n := (do
  let (_,op) ← legacyRules
  match op with
  | .complement => some (BitVec.ofInt n (.negSucc x.toNat))).getD 0

theorem no_default (op : Op) (x y : BitVec n) : historical op x y = some (applyBinary op x y) := by
  rw [applyBinary,historical,legacy_read]
  cases op <;> simp [Law.run,laws,Operators.get,guard]

theorem binary_implements (op : Op) (x y : BitVec n) : applyBinary op x y =
    (match op with | .add => x+y | .band => x &&& y | .bor => x ||| y | .bxor => x ^^^ y) := by
  unfold applyBinary
  rw [typed_binary,acl2,acl_read]
  cases op <;> simp [Law.run,laws,Operators.get,Op.nat, guard, ← BitVec.toNat_or, ← BitVec.toNat_and,
    ← BitVec.toNat_xor, BitVec.add_def]

theorem unary_implements (x : BitVec n) : applyNot x = ~~~x := by
  simp [applyNot,legacy_read]

end AslClosure

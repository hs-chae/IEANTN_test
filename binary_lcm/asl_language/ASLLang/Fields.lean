import ASLLang.FieldInputs
import ASLLang.ArithmeticRules
import ASLLang.Bindings

namespace BinaryLCM.LanguageReference.Fields
open BinaryLCM.ASL BinaryLCM.Reference Arithmetic.SExpr
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

private def lex := Arithmetic.SExpr.tokens

structure Layout where
  highFirst : Bool
  startFirst : Bool
  deriving DecidableEq

private def widthPattern : List String := [
  "case", "empty", "{", "le_fields", "=", "empty_list;",
  "--", "(zero,", "empty_list);", "}", "case", "non_empty",
  "{", "le_fields", "=:", "concat(le_fields1,", "match_singleton_list(field));", "fold_bitvector_fields(tenv,",
  "base_fields,", "le_fields1)", "->", "(start,", "slices1);", "assoc_opt(base_fields,",
  "field)", "=:", "ty_opt;", "te_check(ty_opt", "!=", "none,",
  "TE_BF)", "->", "True;", "ty_opt", "=:", "some(t_field);",
  "get_bitvector_const_width(tenv,", "t_field)", "->", "field_width;", "length", ":=",
  "start", "+", "field_width;", "slices", ":=", "?",
  "?", "slices1);", "--", "(length,", "slices)", "@math_layout",
  "[_];", "}"]

private def writePattern : List String := [
  "case", "empty", "{", "fields", "=", "empty_list;",
  "slices", "=", "empty_list;", "--", "record;", "}",
  "case", "non_empty", "{", "fields", "=:", "match_cons(field_name,",
  "fields1);", "slices", "=:", "match_cons((i1,", "i2),", "slices1);",
  "slice", ":=", "?", "?", "read_from_bitvector(bitvector,", "slice)",
  "->", "record_slices;", "set_field(field_name,", "record_slices,", "record)", "->",
  "record1;", "assign_bitvector_fields(bitvector,", "record1,", "fields1,", "slices1)", "->",
  "result;", "--", "result;", "}"]

/-- Translate the two complete rule bodies, including empty lists, static field
lookup, constant width, slice extraction, record assignment, and recursion. -/
private def readTokenLayout (width write : List String) : Option Layout := do
  let [order,tail] ← ACL.captures widthPattern width | none
  guard (tail == "field_width),")
  let high ← if order == "cons((start," then some true else none
  let [first,second] ← ACL.captures writePattern write | none
  let normal ← if (first,second) == ("make_singleton_list((nvint(i1),","nvint(i2)));") then some true
    else if (first,second) == ("make_singleton_list((nvint(i2),","nvint(i1)));") then some false
    else none
  return ⟨high,normal⟩

def readLayout (width write : String) : Option Layout := readTokenLayout (lex width) (lex write)

theorem layout_checked : readLayout FieldInput.widthSource FieldInput.writeSource =
    some ⟨true,true⟩ := by rfl

private def boolSide : Arithmetic.SExpr → Option Arithmetic.Side
  | .a "v1.val" => some .lhs | .a "v2.val" => some .rhs | _ => none

private def readBooleanRule (raw : List Arithmetic.SExpr.Chunk) : Option (Bool × Arithmetic.Side × Arithmetic.Side) := do
  let [.l [.l [.a "op",.a "binop-p"],.l [.a "v1",.a "val-p"],.l [.a "v2",.a "val-p"]],
      .a ":returns",.l [.a "res",.a "val_result-p"],body] ←
    definition "eval_binop" raw | none
  let .l [.l [.a "binop-case",.a "op"],.l [.a "val-case",.a "v1"],.l [.a "val-case",.a "v2"]]
       :: rows ← app "fty::multicase" body | none
  let [.l [.a "ev_normal", .l [.a "v_bool", .l [.a op,x,y]]]] ←
    choose (.l [.a ":eq",.a ":v_bool",.a ":v_bool"]) rows | none
  let isEq ← if op == "iff" then some true else if op == "xor" then some false else none
  return (isEq,← boolSide x,← boolSide y)

def booleanRule := readBooleanRule Arithmetic.Input.binop

theorem boolean_checked : booleanRule = some (true,.lhs,.rhs) := by rfl

attribute [irreducible] booleanRule readLayout

def typedEqual (a b : Bool) : Option Bool := do
  let (eq,x,y) ← booleanRule
  return ((x.val a b == y.val a b) == eq)

theorem typedEqual_eq (a b : Bool) : typedEqual a b = some (a == b) := by
  rw [typedEqual,boolean_checked]
  cases a <;> cases b <;> rfl

noncomputable def evalTest (s : CoreLanguage.Frame) : CoreLanguage.Test → Option Bool
  | .fixed b => some b
  | .condition c =>
    let f := s.arch.flags
    some (LanguageReference.condition ⟨c,f.n,f.z,f.c,f.v⟩)
  | .zero e b => do
    typedEqual ((← e.eval s) == (← CoreLanguage.sourceZeros 64)) b

theorem evalTest_eq : evalTest = CoreLanguage.Test.eval := by
  funext s t
  cases t with
  | fixed => rfl
  | condition => simp [evalTest,condition_equal,CoreLanguage.Test.eval]
  | zero e b =>
    simp [evalTest,CoreLanguage.Test.eval,typedEqual_eq]

def ranges (law : Layout) (widths : List Nat) : List (Nat × Nat) :=
  (widths.foldl (fun (z : Nat × List (Nat × Nat)) w =>
    (z.1 + w, if law.highFirst then (z.1,w) :: z.2 else z.2 ++ [(z.1,w)])) (0,[])).2

def writeNZCV (v : BitVec 64) : Option Flags := do
  let law ← readLayout FieldInput.widthSource FieldInput.writeSource
  let slices := ranges law [1,1,1,1]
  let updates ← (["N","Z","C","V"].zip slices).mapM fun (name,(i,n)) => do
    let (start,w) := if law.startFirst then (i,n) else (n,i)
    guard (w == 1 && start+w ≤ 4)
    return (name,v.getLsbD start)
  return ⟨← updates.lookup "N",← updates.lookup "Z",← updates.lookup "C",← updates.lookup "V"⟩

theorem writeNZCV_eq (v : BitVec 64) : writeNZCV v =
    some ⟨v.getLsbD 3,v.getLsbD 2,v.getLsbD 1,v.getLsbD 0⟩ := by
  rw [writeNZCV,layout_checked]
  rfl

noncomputable def atom (base : CoreLanguage.Jump → CoreLanguage.Frame → CoreLanguage.Atom →
    Option CoreLanguage.Frame) (j : CoreLanguage.Jump) (s : CoreLanguage.Frame) :
    CoreLanguage.Atom → Option CoreLanguage.Frame
  | .writeFlags e => do
    let flags ← writeNZCV (← e.eval s)
    return {s with arch := s.arch.writeFlags flags}
  | other => base j s other

private theorem write_result (f : CoreLanguage.Frame) (v : Option (BitVec 64)) :
    ((do
      let flags ← writeNZCV (← v)
      return {f with arch := f.arch.writeFlags flags}) : Option CoreLanguage.Frame) =
    (do
      let x ← v
      return {f with arch := f.arch.writeFlags ⟨x.getLsbD 3,x.getLsbD 2,x.getLsbD 1,x.getLsbD 0⟩}) := by
  cases v with
  | none => rfl
  | some x =>
    change (writeNZCV x).bind _ = _
    rw [writeNZCV_eq]
    rfl

theorem atom_equal (base) (h : base = CoreLanguage.Atom.eval) : atom base = CoreLanguage.Atom.eval := by
  subst base
  funext j f a
  cases a with
  | writeFlags e => exact write_result f (e.eval f)
  | _ => rfl

end BinaryLCM.LanguageReference.Fields

import AslClosure.Operators
import AslClosure.DDIInputs

namespace AslClosure.DDI
set_option maxRecDepth 12000

private def rows (s : List String) := (s.map (fun l => String.ofList (l.toList.dropWhile (· == ' ')))).filter (!·.isEmpty)

inductive Binary | unsignedSum | pointAnd | pointOr | pointXor deriving BEq, DecidableEq
structure Rules where
  add : Binary
  band : Binary
  bor : Binary
  bxor : Binary
  flip : Bool
  deriving BEq, DecidableEq

private def point (code : List String) (name tag : String) : Option Binary := do
  let [head,op,len,formula,bar,out,close] := rows code | none
  guard (head == "case " ++ name ++ " {" && op == "op = " ++ tag ++ ";" &&
    len == "same_length(a, b);" && bar == "--" && out == "L_Bitvector(c);" && close == "}")
  match formula with
  | "c := list_map(i, indices(a), and_bit(a[i], b[i]));" => some .pointAnd
  | "c := list_map(i, indices(a), or_bit(a[i], b[i]));" => some .pointOr
  | "c := list_map(i, indices(a), if a[i] = b[i] then zero_bit else one_bit);" => some .pointXor
  | _ => none

def readRules : Option Rules := do
  guard (rows Input.binLiteral == ["case ok {","v1 =: NV_Literal(l1);","v2 =: NV_Literal(l2);",
    "binop_literals(op, l1, l2) -> lit | ;","--","NV_Literal(lit);","}"] &&
    rows Input.unLiteral == ["case ok {","v =: NV_Literal(l);","unop_literals(op, l) -> lit | ;",
      "--","NV_Literal(lit);","}"] &&
    rows Input.badWidth == ["case bitwise_different_bitwidths {","list_len(a) != list_len(b);",
      "--","TypeError(TE_BO);","}"] &&
    rows Input.empty == ["case bitwise_empty {","op in make_set(ADD, AND, OR, SUB, XOR);",
      "a = empty_list;","b = empty_list;","--","L_Bitvector(empty_list);","}"])
  guard (rows Input.addBits == ["case add_bits {","op = ADD;","same_length(a, b);",
    "binary_to_unsigned(a) -> a_val;","binary_to_unsigned(b) -> b_val;",
    "int_to_bits(a_val + b_val, list_len(a)) -> c;","--","L_Bitvector(c);","}"] &&
    rows Input.addInt == ["case add_bits_int {","op = ADD;","binary_to_unsigned(a) -> a_val;",
      "int_to_bits(a_val + b, list_len(a)) -> c;","--","L_Bitvector(c);","}"] &&
    rows Input.unsigned == ["case empty {","bits = empty_list;","--","zero;","}","case non_empty {",
      "bits =: match_cons(b, lower_bits);","binary_to_unsigned(lower_bits) -> tail_value;",
      "n := list_len(lower_bits);","bit_value := if b = one_bit then two ^ n else zero;",
      "--","tail_value + bit_value;","}"])
  let [head,bits,op,map,bar,out,close] := rows Input.notBits | none
  guard (head == "case not_bits {" && bits == "l =: L_Bitvector(bits);" && op == "op = NOT;" &&
    bar == "--" && out == "L_Bitvector(c);" && close == "}")
  let flip ← match map with
    | "c := list_map(b, bits, negate_bit(b));" => some true
    | "c := list_map(b, bits, b);" => some false
    | _ => none
  return ⟨.unsignedSum,← point Input.andBits "and_bits" "AND",← point Input.orBits "or_bits" "OR",
    ← point Input.xorBits "xor_bits" "XOR",flip⟩

def standard : Rules := ⟨.unsignedSum,.pointAnd,.pointOr,.pointXor,true⟩
theorem rule_binding : readRules = some standard := by decide +kernel
attribute [irreducible] readRules

/-- Source list position zero is the high bit. -/
def unsigned : List Bool → Nat
  | [] => 0
  | b :: tail => unsigned tail + (if b then 2^tail.length else 0)

theorem unsigned_bits (bs : List Bool) : unsigned bs = (BitVec.ofBoolListBE bs).toNat := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (unsigned bs + (if b then 2^bs.length else 0)) = (BitVec.cons b (BitVec.ofBoolListBE bs)).toNat
    rw [BitVec.toNat_cons',ih]
    cases b <;> simp [Nat.shiftLeft_eq,Nat.add_comm]

def Rules.get (r : Rules) : Op → Binary
  | .add => r.add | .band => r.band | .bor => r.bor | .bxor => r.bxor

/-- The selected DDI normal judgment on typed literal values, with the source list observed
in its specified most-significant-bit-first order. -/
def Binary.Meaning (r : Binary) (x y z : BitVec n) : Prop :=
  match r with
  | .unsignedSum => z = BitVec.ofNat n (x.toNat + y.toNat)
  | .pointAnd => ∀ i < n, z.getMsbD i = (x.getMsbD i && y.getMsbD i)
  | .pointOr => ∀ i < n, z.getMsbD i = (x.getMsbD i || y.getMsbD i)
  | .pointXor => ∀ i < n, z.getMsbD i = (if x.getMsbD i = y.getMsbD i then false else true)

def BinaryJudgment (op : Op) (x y z : BitVec n) : Prop :=
  ∃ r, readRules = some r ∧ (r.get op).Meaning x y z

def UnaryJudgment (x z : BitVec n) : Prop :=
  ∃ r, readRules = some r ∧ ∀ i < n, z.getMsbD i = (if r.flip then !x.getMsbD i else x.getMsbD i)

private theorem xor_bits (a b : Bool) :
    (a ^^ b) = (if a = b then false else true) := by cases a <;> cases b <;> rfl

theorem legacy_satisfies (op : Op) (x y : BitVec n) : BinaryJudgment op x y (applyBinary op x y) := by
  refine ⟨standard,rule_binding,?_⟩
  rw [binary_implements]
  cases op <;> simp [Binary.Meaning,Rules.get,standard,BitVec.add_def,xor_bits]

theorem legacy_not_satisfies (x : BitVec n) : UnaryJudgment x (applyNot x) := by
  refine ⟨standard,rule_binding,?_⟩
  intro i hi
  simp [unary_implements,standard,hi]

theorem unique {op : Op} {x y a b : BitVec n}
    (ha : BinaryJudgment op x y a) (hb : BinaryJudgment op x y b) : a = b := by
  obtain ⟨r,hr,h⟩ := ha
  obtain ⟨s,hs,k⟩ := hb
  cases Option.some.inj (hr.symm.trans hs)
  cases he : r.get op <;> rw [he] at h k
  · exact h.trans k.symm
  all_goals exact BitVec.eq_of_getMsbD_eq fun i hi => (h i hi).trans (k i hi).symm

theorem unique_not {x a b : BitVec n} (ha : UnaryJudgment x a) (hb : UnaryJudgment x b) : a = b := by
  obtain ⟨r,hr,h⟩ := ha
  obtain ⟨s,hs,k⟩ := hb
  cases Option.some.inj (hr.symm.trans hs)
  exact BitVec.eq_of_getMsbD_eq fun i hi => (h i hi).trans (k i hi).symm

/-- The operational reference selects the unique result of the independently read rule;
the historical interpreter projection proves that a result exists for every typed operand. -/
noncomputable def binary (op : Op) (x y : BitVec n) : BitVec n :=
  Classical.choose (show ∃ z, BinaryJudgment op x y z from ⟨_,legacy_satisfies op x y⟩)

noncomputable def unary (x : BitVec n) : BitVec n :=
  Classical.choose (show ∃ z, UnaryJudgment x z from ⟨_,legacy_not_satisfies x⟩)

theorem binary_legacy (op : Op) (x y : BitVec n) : binary op x y = applyBinary op x y :=
  unique (Classical.choose_spec _) (legacy_satisfies op x y)
theorem unary_legacy (x : BitVec n) : unary x = applyNot x :=
  unique_not (Classical.choose_spec _) (legacy_not_satisfies x)

theorem mixed_add (x : BitVec n) (i : Int) :
    binary .add x (BitVec.ofInt n i) = BitVec.ofInt n ((x.toNat : Int) + i) := by
  rw [binary_legacy,binary_implements,BitVec.ofInt_add]
  simp

end AslClosure.DDI

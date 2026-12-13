import SemanticFP.RangeBounds
import SemanticFP.ExceptionalGuards
import SemanticFP.Operand
import SemanticFP.NaNSource
import SemanticFP.OperandFinite
import SemanticFP.RoundCorrespondence
import SemanticFPInput.Operators

namespace SemanticFP.Arm
open SemanticFPInput

private def statement (op : Operator) := (OperandBody.body op).ordinary

private theorem statement_eq : ∀ op, statement op = (match op with
    | .add => addStmt | .sub => subStmt | .mul => mulStmt | .div => divStmt) := by
  intro op
  rw [statement,OperandBody.stmt_eq]
  cases op <;> simp [OperandBody.arithmetic,addStatement,subStatement,mulStatement,divStatement]

/-- Finite specialization of FPAdd/FPSub/FPMul/FPDiv. Same-signed zero,
nonzero cancellation, signed product/quotient zero and invalid or zero-divisor
guards retain their Arm ordering. The exact real expression and round-call
versus temporary assignment come from the fetched, parsed ASL lines. -/
def finiteBody (op : Operator) (a b : Value) : Option (UInt64 × Bool) :=
  match statement op with
  | .value expr =>
    if OperandBody.finiteAction op a b = some (.zero .first) then some (SpecialSource.encode .zero a.sign,false) else
    let r := expr.eval a.real b.real
    if r=0 then some (SpecialSource.encode .zero (OperandBody.cancelSign op),false)
    else RoundSource.fromDefault (decide (r<0)) |r|
  | .round expr =>
    let choice := OperandBody.finiteAction op a b
    if choice = some .invalid ∨ choice = some (.infinity .eor true) then none
    else if choice = some (.zero .eor) then some (SpecialSource.encode .zero (xor a.sign b.sign),false)
    else
      let r := expr.eval a.real b.real
      RoundSource.fromDefault (decide (r<0)) |r|

def sourceBinary (op : Operator) (x y : UInt64) : Option (UInt64 × Bool) := do
  let nan := NaNSource.process x y (UnpackSource.unpack x false).cls (UnpackSource.unpack y false).cls 0 0
  if nan.isSome then none else
  let a ← UnpackSource.operand x
  let b ← UnpackSource.operand y
  finiteBody op a b

private theorem signed_arithmetic (s t : Bool) (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (nx : x≠0) (ny : y≠0) :
    (decide (signed s x * signed t y < 0) = xor s t ∧
      |signed s x * signed t y| = x*y) ∧
    (decide (signed s x / signed t y < 0) = xor s t ∧
      |signed s x / signed t y| = x/y) := by
  have a := lt_of_le_of_ne hx (Ne.symm nx)
  have b := lt_of_le_of_ne hy (Ne.symm ny)
  have p := mul_pos a b
  have q := div_pos a b
  cases s <;> cases t <;> simp [signed,abs_of_pos,p,q,not_lt_of_ge p.le,not_lt_of_ge q.le,
    neg_div,div_neg]

private theorem add_cases (s t : Bool) (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if x=0 ∧ y=0 ∧ s=t then some (zeroBits s,false) else
      let r := signed s x + signed t y
      if r=0 then some (zeroBits false,false) else round64 (decide (r<0)) |r|) =
    (let r := signed s x + signed t y
     round64 (if r=0 then s && t else decide (r<0)) |r|) := by
  cases s <;> cases t <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> first | rfl | simp_all [round64]
  all_goals
    have zx : x=0 := by linarith
    have zy : y=0 := by linarith
    simp_all

theorem finiteBody_agrees (op : Operator) (a b : Value)
    (ha : 0 ≤ a.magnitude) (hb : 0 ≤ b.magnitude) : finiteBody op a b = calculate op a b := by
  cases op with
  | add =>
    have selected : (OperandBody.finiteAction .add a b = some (.zero .first)) ↔
        a.magnitude=0 ∧ b.magnitude=0 ∧ a.sign=b.sign := by
      rw [OperandBody.finite_add]; split <;> simp_all
    simp only [finiteBody,SpecialSource.zero_eq,OperandBody.cancel_eq,RoundSource.abs_agrees,selected,statement_eq,addStatement,calculate,Clause.Formula.eval,
      decide_false,Bool.xor_false,Value.real,reduceCtorEq]
    exact add_cases _ _ _ _ ha hb
  | sub =>
    have selected : (OperandBody.finiteAction .sub a b = some (.zero .first)) ↔
        a.magnitude=0 ∧ b.magnitude=0 ∧ (a.sign != b.sign) := by
      rw [OperandBody.finite_sub]; split <;> simp_all
    simp only [finiteBody,SpecialSource.zero_eq,OperandBody.cancel_eq,RoundSource.abs_agrees,selected,statement_eq,subStatement,calculate,Clause.Formula.eval,
      decide_true,Bool.xor_true,Value.real]
    have sign : signed (!b.sign) b.magnitude = -signed b.sign b.magnitude := by
      cases h : b.sign <;> simp [signed]
    have cond : (a.sign != b.sign) = true ↔ a.sign = !b.sign := by
      cases a.sign <;> cases b.sign <;> decide
    simpa only [cond,sign,sub_eq_add_neg] using add_cases a.sign (!b.sign) _ _ ha hb
  | mul =>
    simp only [finiteBody,SpecialSource.zero_eq,OperandBody.cancel_eq,RoundSource.abs_agrees,OperandBody.finite_mul,statement_eq,mulStatement,calculate,Clause.Formula.eval,Value.real]
    by_cases ax : a.magnitude=0
    · simp [ax,round64]
    by_cases bx : b.magnitude=0
    · simp [bx,round64]
    obtain ⟨⟨sg,ab⟩,_⟩ := signed_arithmetic a.sign b.sign _ _ ha hb ax bx
    simp [ax,bx,ab]
    all_goals congr 1
  | div =>
    simp only [finiteBody,SpecialSource.zero_eq,OperandBody.cancel_eq,RoundSource.abs_agrees,OperandBody.finite_div,statement_eq,divStatement,calculate,Clause.Formula.eval,Value.real]
    by_cases bx : b.magnitude=0
    · simp [bx]
    by_cases ax : a.magnitude=0
    · simp [ax,bx,round64]
    obtain ⟨_,sg,ab⟩ := signed_arithmetic a.sign b.sign _ _ ha hb ax bx
    simp [ax,bx,ab]
    all_goals congr 1

theorem binary_source_agrees (op : Operator) (x y : UInt64) :
    binary64 op x y = sourceBinary op x y := by
  unfold binary64 sourceBinary
  rw [UnpackSource.operand_eq,UnpackSource.operand_eq]
  cases a : unpack64 x with
  | none =>
    simp only [Bind.bind,Option.bind]
    split <;> rfl
  | some av =>
    cases b : unpack64 y with
    | none =>
      simp only [Bind.bind,Option.bind]
      split <;> rfl
    | some bv =>
      rw [NaNSource.process_none_of_admitted _ _ a b]
      simpa using (finiteBody_agrees _ _ _ (unpack_magnitude_nonneg a) (unpack_magnitude_nonneg b)).symm

end SemanticFP.Arm

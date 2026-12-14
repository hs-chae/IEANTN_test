import TinyRound

namespace ExactTiny
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

instance (x y : UInt64) : Decidable (Domain x y) := inferInstanceAs (Decidable (_ ∧ _))

def value (w : UInt64) : Value := ⟨signField w,UnpackSource.normalMagnitude (expField w) (fracField w)⟩

theorem normal_operand (w : UInt64) (h : Normal w) : unpack64 w=some (value w) := by
  change (if expField w=0 then _ else if expField w=2047 then _ else _)=_
  rw [if_neg (Nat.ne_of_gt h.1),if_neg (Nat.ne_of_lt h.2)]
  rfl

/-- The extension checks the source input-denormal status, NaN ordering, ordinary
    FADD assignment and both rounding exception guards before returning a result. -/
def add (fpcr : UInt32) (x y : UInt64) (fpsr : Nat) : Option (UInt64 × Nat) := do
  guard (fpcr=0)
  guard (Domain x y)
  let .a64 s := readStatus x fpcr fpsr | none
  let .a64 t := readStatus y fpcr s | none
  let nan := NaNSource.process x y (unpack x false).cls (unpack y false).cls fpcr t
  guard nan.isNone
  let a ← operand x
  let b ← operand y
  let action := OperandBody.finiteAction .add a b
  guard action.isNone
  let .value expr := (OperandBody.body .add).ordinary | none
  let r := expr.eval a.real b.real
  if r=0 then none else round (decide (r<0)) |r| t

theorem accepted (x y : UInt64) (fpsr : Nat) (dom : Domain x y) :
    add 0 x y fpsr=some (bits (decide (sum x y<0)) (fraction x y),fpsr) := by
  let a := value x
  let b := value y
  have ax := normal_operand x dom.1
  have by' := normal_operand y dom.2.1
  have aa := accepted_value ax
  have bb := accepted_value by'
  have signs : (value x).sign ≠ (value y).sign := dom.2.2.1
  have act : OperandBody.finiteAction .add (value x) (value y) = none := by
    rw [OperandBody.finite_add]; simp [signs]
  have nan : NaNSource.process x y (unpack x false).cls (unpack y false).cls 0 fpsr=none := by
    simp [NaNSource.process,NaNSource.absent_on_finite _ _ aa.1 bb.1]
  have statement : (OperandBody.body .add).ordinary=.value (.binary .add .operand1 .operand2) :=
    OperandBody.stmt_eq .add
  have nz : sum x y≠0 := abs_pos.mp dom.2.2.2.1
  obtain ⟨hp,hq,grid⟩ := on_lattice x y dom
  rw [add]
  simp only [guard_true,Option.bind_some,dom,fixed_status,nan,Option.isNone_none,
    operand_eq,ax,by',act,statement,Clause.Formula.eval,aa.2,bb.2,pure,bind]
  change (if sum x y=0 then _ else _)=_
  rw [if_neg nz]
  exact round_exact _ _ _ _ hp hq grid

theorem disjoint (x y : UInt64) (dom : Domain x y) : ¬admissible .add x y := by
  intro adm
  obtain ⟨a,b,ha,hb,mag⟩ := exact_range_of_admissible adm
  change SemanticFP.normalMagnitude |a.real + b.real| at mag
  rw [(accepted_value ha).2,(accepted_value hb).2] at mag
  change SemanticFP.normalMagnitude |sum x y| at mag
  obtain h|h := mag
  · exact (ne_of_gt dom.2.2.2.1) h
  · exact (not_le_of_gt dom.2.2.2.2) h.1

theorem old_fails (x y : UInt64) (dom : Domain x y) : sourceBinary .add x y=none := by
  rw [←binary_source_agrees]
  cases e : binary64 .add x y with
  | none => rfl
  | some w => exact (disjoint x y dom ((admitted_iff_return ..).mpr ⟨w,e⟩)).elim

theorem outside (x y : UInt64) (fpsr : Nat) (h : ¬Domain x y) : add 0 x y fpsr=none := by
  simp [add,h]

end ExactTiny

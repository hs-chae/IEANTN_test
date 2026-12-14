import OverflowRound

namespace AddOverflow
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny

def Domain (x y : UInt64) : Prop :=
  Normal x ∧ Normal y ∧ overflowMidpoint ≤ |sum x y|

instance (x y : UInt64) : Decidable (Domain x y) := inferInstanceAs (Decidable (_ ∧ _))

def add (fpcr : UInt32) (x y : UInt64) (fpsr : Nat) : Option (UInt64 × Nat) := do
  guard (fpcr=0)
  guard (Domain x y)
  let .a64 s := readStatus x fpcr fpsr | none
  let .a64 t := readStatus y fpcr s | none
  let nan := NaNSource.process x y (unpack x false).cls (unpack y false).cls fpcr t
  guard nan.isNone
  let a ← operand x
  let b ← operand y
  guard (OperandBody.finiteAction .add a b).isNone
  let .value expr := (OperandBody.body .add).ordinary | none
  let r := expr.eval a.real b.real
  if r=0 then none else AddOverflow.round (decide (r<0)) |r| t

theorem accepted {x y : UInt64} (h : Domain x y) (fpsr : Nat) :
    add 0 x y fpsr=some (infinity (decide (sum x y<0)),(fpsr ||| 4) ||| 16) := by
  have ax := normal_operand x h.1
  have by' := normal_operand y h.2.1
  have aa := accepted_value ax
  have bb := accepted_value by'
  have positive := lt_of_lt_of_le (zpow_pos (by norm_num : (0:ℚ)<2) (-1022:ℤ)) (magnitude_bounds x h.1).1
  have act : OperandBody.finiteAction .add (value x) (value y)=none := by
    rw [OperandBody.finite_add]; simp [positive.ne']
  have nan : NaNSource.process x y (unpack x false).cls (unpack y false).cls 0 fpsr=none := by
    simp [NaNSource.process,NaNSource.absent_on_finite _ _ aa.1 bb.1]
  have statement : (OperandBody.body .add).ordinary=.value (.binary .add .operand1 .operand2) :=
    OperandBody.stmt_eq .add
  have nz := abs_pos.mp (threshold_pos.trans_le h.2.2)
  rw [add]
  simp only [guard_true,Option.bind_some,h,fixed_status,nan,Option.isNone_none,
    operand_eq,ax,by',act,statement,Clause.Formula.eval,aa.2,bb.2,pure,bind]
  change (if sum x y=0 then _ else _)=_
  rw [if_neg nz]
  exact round_large _ _ _ h.2.2

theorem rejected {x y} (h : ¬Domain x y) (fpsr : Nat) : add 0 x y fpsr=none := by simp [add,h]

theorem disjoint {x y} (h : Domain x y) (fpsr : Nat) : ExactTiny.lane x y fpsr=none := by
  cases eq : ExactTiny.lane x y fpsr with
  | none => rfl
  | some w => exact (not_lt_of_ge h.2.2 ((returns_iff h.1 h.2.1 fpsr).1 ⟨w,eq⟩)).elim

/-- Earlier successes have priority, including signed-zero callers. The new
    source route handles the disjoint normal-input overflow region at FPCR zero. -/
def lane (x y : UInt64) (fpsr : Nat) : Option (UInt64 × Nat) :=
  (ExactTiny.lane x y fpsr).orElse fun _ => add 0 x y fpsr

theorem preserves {x y fpsr z} (ok : ExactTiny.lane x y fpsr=some z) :
    lane x y fpsr=some z := by simp [lane,ok]

theorem large_word {x y} (h : Domain x y) (fpsr : Nat) :
    lane x y fpsr=some (infinity (decide (sum x y<0)),(fpsr ||| 4) ||| 16) := by
  simp [lane,disjoint h fpsr,accepted h fpsr]

theorem classified {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    (|sum x y|<overflowMidpoint ∧ ∃ (w : UInt64) (ix : Bool),
      lane x y fpsr=some (w,if ix then fpsr ||| 16 else fpsr) ∧
      ((unpack w false).cls=.zero ∨ (unpack w false).cls=.nonzero) ∧
      ∀ other : UInt64, ((unpack other false).cls=.zero ∨ (unpack other false).cls=.nonzero) →
        |sum x y-(unpack w false).value|≤|sum x y-(unpack other false).value|) ∨
    (overflowMidpoint≤|sum x y| ∧ lane x y fpsr=some (infinity (decide (sum x y<0)),(fpsr ||| 4) ||| 16)) := by
  by_cases small : |sum x y|<overflowMidpoint
  · obtain ⟨w,ix,ok,finite,nearest⟩ := returned_nearest a b fpsr small
    exact Or.inl ⟨small,w,ix,preserves ok,finite,nearest⟩
  · exact Or.inr ⟨le_of_not_gt small,large_word ⟨a,b,le_of_not_gt small⟩ fpsr⟩

theorem total {x y} (a : Normal x) (b : Normal y) (fpsr : Nat) :
    ∃ w status, lane x y fpsr=some (w,status) := by
  obtain ⟨_,w,ix,result,_⟩|⟨_,result⟩ := classified a b fpsr
  · exact ⟨_,_,result⟩
  · exact ⟨_,_,result⟩

theorem infinity_fields (s : Bool) : (unpack (infinity s) false).cls=.infinity ∧
    (unpack (infinity s) false).sign=s := by
  rw [cases64]; cases s <;> decide +kernel

end AddOverflow

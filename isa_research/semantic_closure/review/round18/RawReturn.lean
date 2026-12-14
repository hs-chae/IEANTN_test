import FiniteRound
import RawSpecial

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource ExactTiny
set_option maxRecDepth 65536

private def unwrap (item : UInt64 × StatusSource.Result) : Option (UInt64 × Nat) :=
  match item.2 with | .a64 t => some (item.1,t) | _ => none

/-- Read the caller's two raw registers, honor the parsed ordered special
    actions, and execute the parsed ordinary FADD arithmetic when selected. -/
def source (fpcr : UInt32) (x y : UInt64) (fpsr : Nat) : Option (UInt64 × Nat) := do
  guard (fpcr=0)
  let .a64 first := readStatus x fpcr fpsr | none
  let .a64 status := readStatus y fpcr first | none
  let a := unpack x (RegisterSource.controls fpcr).flush
  let b := unpack y (RegisterSource.controls fpcr).flush
  match NaNSource.process x y a.cls b.cls fpcr status with
  | some n => unwrap n
  | none =>
    match OperandBody.special .add a b fpcr status with
    | some n => unwrap n
    | none =>
      let .value expr := (OperandBody.body .add).ordinary | none
      rounded (expr.eval a.value b.value) status

def expected (x y : UInt64) (fpsr : Nat) :=
  let a := unpack x false
  let b := unpack y false
  (nanWord x y a.cls b.cls fpsr).orElse (fun _ => (specialWord a b fpsr).orElse fun _ => rounded (sum x y) fpsr)

theorem source_eq (x y : UInt64) (fpsr : Nat) : source 0 x y fpsr=expected x y fpsr := by
  have stmt : (OperandBody.body .add).ordinary=.value (.binary .add .operand1 .operand2) := OperandBody.stmt_eq .add
  rw [source]
  simp only [guard_true,Option.bind_some,fixed_status,RegisterSource.controls_eq,default_controls,
    nan_eq,special_eq,stmt,Clause.Formula.eval,expected]
  cases h : nanWord x y (unpack x false).cls (unpack y false).cls fpsr with
  | some p => cases p; rfl
  | none =>
    simp only [Option.map_none,Option.orElse_none]
    cases g : specialWord (unpack x false) (unpack y false) fpsr with
    | some p => cases p; rfl
    | none => rfl

theorem nondefault (fpcr : UInt32) (h : fpcr≠0) (x y : UInt64) (fpsr : Nat) : source fpcr x y fpsr=none := by
  simp [source,h]

def Allowed (m : Nat) : Prop := m=0 ∨ m=1 ∨ m=16 ∨ m=20

private theorem nan_mask {x y a b fpsr w t} (h : nanWord x y a b fpsr=some (w,t)) :
    ∃ m, Allowed m ∧ t=fpsr ||| m := by
  unfold nanWord at h
  split_ifs at h <;> simp_all only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq]
  all_goals first | exact ⟨1,Or.inr (Or.inl rfl),h.2.symm⟩ | exact ⟨0,Or.inl rfl,by simp [←h.2]⟩

private theorem special_mask {a b fpsr w t} (h : specialWord a b fpsr=some (w,t)) :
    ∃ m, Allowed m ∧ t=fpsr ||| m := by
  unfold specialWord action at h
  split_ifs at h <;> simp_all only [Option.map_some,Option.map_none,Option.some.injEq,Prod.mk.injEq,reduceCtorEq]
  all_goals first | exact ⟨1,Or.inr (Or.inl rfl),h.2.symm⟩ | exact ⟨0,Or.inl rfl,by simp [←h.2]⟩

private theorem nonspecial {x y fpsr} (n : nanWord x y (unpack x false).cls (unpack y false).cls fpsr=none)
    (s : specialWord (unpack x false) (unpack y false) fpsr=none) : Finite x ∧ Finite y := by
  have nn : (unpack x false).cls≠.snan ∧ (unpack y false).cls≠.snan ∧
      (unpack x false).cls≠.qnan ∧ (unpack y false).cls≠.qnan := by
    unfold nanWord at n; split_ifs at n <;> simp_all
  have aa : action (unpack x false).cls (unpack x false).sign (unpack y false).cls (unpack y false).sign=none := by
    simpa [specialWord] using s
  have rule (c d : Kind) (i j : Bool) (a : c≠.snan) (b : d≠.snan) (e : c≠.qnan) (f : d≠.qnan)
      (z : action c i d j=none) : (c=.zero ∨ c=.nonzero) ∧ (d=.zero ∨ d=.nonzero) := by
    cases c <;> cases d <;> simp_all <;> cases i <;> cases j <;> simp [action] at z
  exact rule _ _ _ _ nn.1 nn.2.1 nn.2.2.1 nn.2.2.2 aa

theorem raw_total (x y : UInt64) (fpsr : Nat) :
    ∃ w m, Allowed m ∧ source 0 x y fpsr=some (w,fpsr ||| m) := by
  rw [source_eq,expected]
  cases n : nanWord x y (unpack x false).cls (unpack y false).cls fpsr with
  | some p =>
    obtain ⟨w,t⟩ := p
    obtain ⟨m,h,rfl⟩ := nan_mask n
    exact ⟨w,m,h,rfl⟩
  | none =>
    cases s : specialWord (unpack x false) (unpack y false) fpsr with
    | some p =>
      obtain ⟨w,t⟩ := p
      obtain ⟨m,h,rfl⟩ := special_mask s
      exact ⟨w,m,h,rfl⟩
    | none =>
      have ⟨xfin,yfin⟩ := nonspecial n s
      obtain ⟨w,m,h,ok⟩ := finite_total xfin yfin fpsr
      exact ⟨w,m,h.elim Or.inl (Or.inr ∘ Or.inr),ok⟩

end RawAdd

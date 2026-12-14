import OverflowObserve

namespace RawAdd
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource SemanticFP.OperandBody

def action (a : Kind) (s : Bool) (b : Kind) (t : Bool) : Option Action :=
  if a=.infinity ∧ b=.infinity ∧ s≠t then some .invalid
  else if (a=.infinity ∧ s=false) ∨ (b=.infinity ∧ t=false) then some (.infinity (.constant false) false)
  else if (a=.infinity ∧ s=true) ∨ (b=.infinity ∧ t=true) then some (.infinity (.constant true) false)
  else if a=.zero ∧ b=.zero ∧ s=t then some (.zero .first)
  else none

private def shape (c : Kind) (s : Bool) : Outcome := ⟨c,s,0,0,0,false⟩

theorem action_eq (a b : Outcome) :
    select .add (env a b)=action a.cls a.sign b.cls b.sign := by
  rw [select_eq,Guard.selection]
  have check : ∀ (c : Kind) (s : Bool) (d : Kind) (t : Bool),
      ((Guard.body .add).findIdx? (Guard.eval (env (shape c s) (shape d t)))).bind (fun n => (actions .add)[n]?) =
      action c s d t := by
    intro c s d t; cases c <;> cases d <;> cases s <;> cases t <;> rfl
  exact check a.cls a.sign b.cls b.sign

def nanWord (x y : UInt64) (a b : Kind) (fpsr : Nat) : Option (UInt64 × Nat) :=
  let quiet (w : UInt64) := (w.toNat ||| (1 <<< 51)).toUInt64
  if a=.snan then some (quiet x,fpsr ||| 1)
  else if b=.snan then some (quiet y,fpsr ||| 1)
  else if a=.qnan then some (x,fpsr)
  else if b=.qnan then some (y,fpsr)
  else none

def a64Word (result : UInt64 × Nat) : UInt64 × StatusSource.Result := (result.1,.a64 result.2)

theorem nan_eq (x y : UInt64) (a b : Kind) (fpsr : Nat) :
    NaNSource.process x y a b 0 fpsr=(nanWord x y a b fpsr).map a64Word := by
  cases a <;> cases b <;> simp [NaNSource.process,NaNSource.chosen_eq,NaNSource.quiet_eq,
    RegisterSource.controls_eq,default_controls,StatusSource.process_eq,StatusSource.bitPosition,nanWord,a64Word]

def specialWord (a b : Outcome) (fpsr : Nat) : Option (UInt64 × Nat) :=
  (action a.cls a.sign b.cls b.sign).map fun act =>
    match act with
    | .invalid => (0x7ff8000000000000,fpsr ||| 1)
    | .infinity s _ => (AddOverflow.infinity (signValue s a.sign b.sign),fpsr)
    | .zero s => (zeroBits (signValue s a.sign b.sign),fpsr)

theorem special_eq (a b : Outcome) (fpsr : Nat) :
    special .add a b 0 fpsr=(specialWord a b fpsr).map a64Word := by
  rw [special,action_eq]
  unfold specialWord action
  split_ifs <;> simp [OperandBody.apply,SpecialSource.encode_eq,RegisterSource.a64_eq,
    StatusSource.process_eq,StatusSource.bitPosition,a64Word,AddOverflow.infinity,signValue]

end RawAdd

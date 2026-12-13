import SemanticFP.OperandActions
import SemanticFP.ModeSource

namespace SemanticFP.OperandBody
open Arm

def finiteAction (op : Operator) (a b : Value) := select op (Guard.finiteEnv a b)

private theorem finite_form (op : Operator) (a b : Value) : finiteAction op a b =
    (Guard.finite op a b).bind fun i => (actions op)[i]? := select_eq _ _

theorem finite_add (a b : Value) : finiteAction .add a b =
    (if a.magnitude=0 ∧ b.magnitude=0 ∧ a.sign=b.sign then some (.zero .first) else none) := by
  rw [finite_form,Guard.finite_add]; split <;> rfl
theorem finite_sub (a b : Value) : finiteAction .sub a b =
    (if a.magnitude=0 ∧ b.magnitude=0 ∧ (a.sign != b.sign) then some (.zero .first) else none) := by
  rw [finite_form,Guard.finite_sub]; split <;> rfl
theorem finite_mul (a b : Value) : finiteAction .mul a b =
    (if a.magnitude=0 ∨ b.magnitude=0 then some (.zero .eor) else none) := by
  rw [finite_form,Guard.finite_mul]; split <;> rfl
theorem finite_div (a b : Value) : finiteAction .div a b =
    (if b.magnitude=0 then (if a.magnitude=0 then some .invalid else some (.infinity .eor true))
     else if a.magnitude=0 then some (.zero .eor) else none) := by
  rw [finite_form,Guard.finite_div]; split_ifs <;> rfl

def cancelSign (op : Operator) : Bool :=
  if ModeSource.decode 0 = some .neg then (body op).cancelTrue else (body op).cancelFalse

theorem cancel_eq (op : Operator) : cancelSign op = false := by
  have h := congrArg (fun p : List Action × Clause.Assign × Bool × Bool => p.2.2.2) (body_fields op)
  simpa [cancelSign,ModeSource.default_even,project] using h

theorem stmt_eq (op : Operator) : (body op).ordinary = arithmetic op :=
  congrArg (fun p : List Action × Clause.Assign × Bool × Bool => p.2.1) (body_fields op)

end SemanticFP.OperandBody

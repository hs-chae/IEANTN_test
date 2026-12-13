import SemanticFP.OperandBody

namespace SemanticFP.OperandBody
open Procedure Arm UnpackSource

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option cbv.maxSteps 12000000
private theorem associated (op : Operator) :
    (readAll (parser op) (lines op)).bind guards = some (Guard.body op) := by
  cases op <;> cbv

theorem source_guards (op : Operator) : guards (body op) = some (Guard.body op) := by
  have g (o : Option Binary) (h : o.isSome) (v) (eq : o.bind guards=some v) :
      guards (o.get h) = some v := by
    cases o <;> simp_all
  exact g _ _ _ (associated op)

def select (op : Operator) (env : Guard.Variable → Bool) : Option Action := do
  let rules := (guards (body op)).get (by rw [source_guards]; rfl)
  let i ← rules.findIdx? (Guard.eval env)
  ((body op).branches.map Prod.snd)[i]?

theorem select_eq (op : Operator) (env : Guard.Variable → Bool) :
    select op env = (Guard.selected op env).bind fun n => (actions op)[n]? := by
  have a := congrArg Prod.fst (body_fields op)
  change (body op).branches.map Prod.snd = actions op at a
  simp [select,source_guards,Guard.selection,a]

def signValue (s : Sign) (a b : Bool) : Bool := match s with
  | .constant v => v | .first => a | .eor => xor a b

def apply (act : Action) (a b : Outcome) : UInt64 × Option StatusSource.Exception :=
  match act with
  | .invalid => (SpecialSource.encode .defaultNaN false,some .invalid)
  | .infinity s dz => (SpecialSource.encode .infinity (signValue s a.sign b.sign),
                       if dz && a.cls != .infinity then some .divZero else none)
  | .zero s => (SpecialSource.encode .zero (signValue s a.sign b.sign),none)

def env (a b : Outcome) : Guard.Variable → Bool
  | .inf1 => a.cls=.infinity | .inf2 => b.cls=.infinity
  | .zero1 => a.cls=.zero | .zero2 => b.cls=.zero
  | .sign1 => a.sign | .sign2 => b.sign

/-- None requests execution of the ordinary arithmetic path. A special result
carries the encoded word and the cumulative-status/trap update when applicable. -/
def special (op : Operator) (a b : Outcome) (fpcr : UInt32) (fpsr : Nat) :
    Option (UInt64 × StatusSource.Result) := do
  let act ← select op (env a b)
  let (bits,exc) := apply act a b
  let status ← match exc with
    | none => pure (.a64 fpsr)
    | some e => RegisterSource.a64 e fpcr fpsr
  return (bits,status)

theorem special_according_to_source (op : Operator) (a b : Outcome) (fpcr : UInt32) (fpsr : Nat) :
    special op a b fpcr fpsr =
      ((Guard.selected op (env a b)).bind fun i => (actions op)[i]?).map fun act =>
        let (bits,exc) := apply act a b
        (bits,match exc with | none => .a64 fpsr | some e => StatusSource.process e fpcr.toNat fpsr 0 false) := by
  unfold special
  rw [select_eq]
  cases ((Guard.selected op (env a b)).bind fun i => (actions op)[i]?) with
  | none => rfl
  | some act =>
    cases r : apply act a b with
    | mk bits exc => cases exc <;> simp [r,RegisterSource.a64_eq]

end SemanticFP.OperandBody

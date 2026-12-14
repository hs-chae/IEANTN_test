import RawSpecial
import TinyFlags

namespace RawAdd
open SemanticFP SemanticFPInput Procedure UnpackSource
set_option maxRecDepth 65536
set_option cbv.maxSteps 8000000

/-- Alter the operand variable bindings in the four parsed NaN-priority
    branches; leave the procedure signature and assert unchanged. -/
private def swapName (s : String) := match s with
  | "type1" => "type2" | "type2" => "type1" | "op1" => "op2" | "op2" => "op1" | x => x

def reversed := rowsFPProcessNaNs.map fun r =>
  if r.1=4 ∨ r.1=8 then (r.1,r.2.map swapName) else r

def wordFromRows (rows : List Row) (x y : UInt64) (a b : Kind) (fpsr : Nat) : Option (UInt64 × StatusSource.Result) := do
  let order ← readAll NaNSource.selectParser rows
  let p ← order.find? fun t => (if t.1=.left then a else b)=t.2
  let (word,event) := if p.1=.left then NaNSource.quiet x a (RegisterSource.controls 0).defaultNaN
    else NaNSource.quiet y b (RegisterSource.controls 0).defaultNaN
  return (word,if event then StatusSource.process .invalid 0 fpsr 0 false else .a64 fpsr)

theorem frozen_word (x y : UInt64) (a b : Kind) (fpsr : Nat) :
    wordFromRows rowsFPProcessNaNs x y a b fpsr=NaNSource.process x y a b 0 fpsr := by
  cases a <;> cases b <;> simp [wordFromRows,NaNSource.priorities,NaNSource.process,NaNSource.chosen_eq,
    NaNSource.order,List.find?_cons]

theorem reverse_parses : readAll NaNSource.selectParser reversed=
    some [(.right,.snan),(.left,.snan),(.right,.qnan),(.left,.qnan)] := by cbv

theorem different_payloads (fpsr : Nat) :
    wordFromRows rowsFPProcessNaNs 0x7ff8000000000011 0xfff8000000000023 .qnan .qnan fpsr=
      some (0x7ff8000000000011,.a64 fpsr) ∧
    wordFromRows reversed 0x7ff8000000000011 0xfff8000000000023 .qnan .qnan fpsr=
      some (0xfff8000000000023,.a64 fpsr) := by
  constructor
  · rw [frozen_word,nan_eq]; rfl
  · simp [wordFromRows,reverse_parses,List.find?_cons,NaNSource.quiet_eq,RegisterSource.controls_eq,Arm.default_controls]

/-- A least nonzero subnormal at default control has no input-denormal event.
    FZ changes the input class and raises IDC; IDE also enables the source's
    implementation-defined trap. The exact tiny rounding guard differs from IXE. -/
theorem controls (fpsr : Nat) :
    readStatus 1 0 fpsr=.a64 fpsr ∧ readStatus 1 0x01000000 fpsr=.a64 (fpsr ||| 128) ∧
    readStatus 1 0x01008000 fpsr=.implementationDefinedTrap ∧
    ExactTiny.statusAfter rowsFPRound 0 0x800 fpsr=some .implementationDefinedTrap ∧
    ExactTiny.statusAfter rowsFPRound 0 0x1000 fpsr=some (.a64 fpsr) := by
  refine ⟨fixed_status _ _,?_,?_,ExactTiny.exact_ufe _,ExactTiny.exact_ixe _⟩
  · rw [read_status]; rfl
  · rw [read_status]; rfl

end RawAdd

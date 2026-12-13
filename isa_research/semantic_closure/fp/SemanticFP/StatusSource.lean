import SemanticFP.Procedure
import SemanticFP.Reference

namespace SemanticFP.StatusSource
open Procedure SemanticFPInput

inductive Exception | invalid | divZero | overflow | underflow | inexact | denorm deriving DecidableEq, Repr
structure Rule where
  invalid : Nat
  divZero : Nat
  overflow : Nat
  underflow : Nat
  inexact : Nat
  denorm : Nat
  enableOffset : Nat
  trapWhen : Bool
  write32 : Bool
  write64 : Bool
  deriving DecidableEq, Repr

private def bitRow (name : String) : Reader Nat := do
  let b ← one 8 (["when",name] ++ (tokens! "cumul = ? ;"))
  nat b

def parser : Reader Rule := do
  expect 0 (tokens! "FPProcessException ( FPExc exception , FPCRType fpcr )")
  expect 4 (tokens! "case exception of")
  let invalid ← bitRow "FPExc_InvalidOp"
  let divZero ← bitRow "FPExc_DivideByZero"
  let overflow ← bitRow "FPExc_Overflow"
  let underflow ← bitRow "FPExc_Underflow"
  let inexact ← bitRow "FPExc_Inexact"
  let denorm ← bitRow "FPExc_InputDenorm"
  let offset ← nat (← one 4 (tokens! "enable = cumul + ? ;"))
  let trap ← bit (← one 4 (tokens! "if fpcr < enable > == ? then"))
  expect 8 ["IMPLEMENTATION_DEFINED","\"floating-point trap handling\"",";"]
  expect 4 (tokens! "elsif UsingAArch32 ( ) then")
  let w32 ← bit (← one 8 (tokens! "FPSCR < cumul > = ? ;"))
  expect 4 (tokens! "else")
  let w64 ← bit (← one 8 (tokens! "FPSR < cumul > = ? ;"))
  expect 4 (tokens! "return ;")
  return ⟨invalid,divZero,overflow,underflow,inexact,denorm,offset,trap,w32,w64⟩

def expected : Rule := ⟨0,1,2,3,4,7,8,true,true,true⟩
set_option maxRecDepth 65536
set_option cbv.maxSteps 2000000
theorem source_parses : readAll parser rowsFPProcessException = some expected := by cbv
def rule := (readAll parser rowsFPProcessException).get (by rw [source_parses]; rfl)
theorem rule_eq : rule = expected := by simp [rule,source_parses]

def Rule.cumulative (r : Rule) : Exception → Nat
  | .invalid => r.invalid | .divZero => r.divZero | .overflow => r.overflow
  | .underflow => r.underflow | .inexact => r.inexact | .denorm => r.denorm

inductive Result | implementationDefinedTrap | a32 (fpscr : Nat) | a64 (fpsr : Nat) deriving DecidableEq, Repr
def assign (old pos : Nat) (v : Bool) :=
  if v then old ||| (1 <<< pos) else old ^^^ (old &&& (1 <<< pos))

def process (exc : Exception) (fpcr fpsr fpscr : Nat) (isA32 : Bool) : Result :=
  let pos := rule.cumulative exc
  if fpcr.testBit (pos+rule.enableOffset) = rule.trapWhen then .implementationDefinedTrap
  else if isA32 then .a32 (assign fpscr pos rule.write32) else .a64 (assign fpsr pos rule.write64)

def bitPosition : Exception → Nat
  | .invalid => 0 | .divZero => 1 | .overflow => 2 | .underflow => 3 | .inexact => 4 | .denorm => 7

/-- All six exception classes, every control word, both architectural status sinks.
The enabled branch is the source's explicit implementation-defined outcome. -/
theorem process_eq (exc : Exception) (fpcr fpsr fpscr : Nat) (isA32 : Bool) :
    process exc fpcr fpsr fpscr isA32 =
      if fpcr.testBit (bitPosition exc + 8) then .implementationDefinedTrap
      else if isA32 then .a32 (fpscr ||| (1 <<< bitPosition exc))
      else .a64 (fpsr ||| (1 <<< bitPosition exc)) := by
  unfold process
  rw [rule_eq]
  cases exc <;> rfl

def inexactFPSR (old : Nat) (ix : Bool) : Nat :=
  if ix then
    match process .inexact 0 old 0 false with
    | .a64 value => value | _ => old
  else old

theorem inexact_eq (old : Nat) (ix : Bool) : inexactFPSR old ix = Arm.updateFPSR old ix := by
  cases ix <;> simp [inexactFPSR,process_eq,bitPosition,Arm.updateFPSR]

end SemanticFP.StatusSource

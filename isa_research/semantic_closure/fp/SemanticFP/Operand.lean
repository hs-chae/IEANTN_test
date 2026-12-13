import SemanticFP.UnpackCorrespondence
import SemanticFP.StatusSource
import SemanticFP.RegisterSource

namespace SemanticFP.UnpackSource
open Arm StatusSource

/-- If the parsed unpack helper invokes FPProcessException, execute the parsed
status handler. With no event, leave the AArch64 status unmodified. -/
def readStatus (w : UInt64) (fpcr : UInt32) (fpsr : Nat) : StatusSource.Result :=
  let r := unpack w (RegisterSource.controls fpcr).flush
  if r.inputDenorm then process .denorm fpcr.toNat fpsr 0 false else .a64 fpsr

theorem read_status (w : UInt64) (fpcr : UInt32) (fpsr : Nat) :
    readStatus w fpcr fpsr =
    (if (controls fpcr).flush ∧ expField w=0 ∧ fracField w≠0 then
       if fpcr.toNat.testBit 15 then .implementationDefinedTrap else .a64 (fpsr ||| 128)
     else .a64 fpsr) := by
  cases h : (controls fpcr).flush <;> simp [readStatus,RegisterSource.controls_eq,h,zero_status,flush_event,process_eq,bitPosition]

theorem fixed_status (w : UInt64) (fpsr : Nat) : readStatus w 0 fpsr = .a64 fpsr := by
  rw [read_status,default_controls]
  simp

def operand (w : UInt64) : Option Value :=
  let r := unpack w (RegisterSource.controls 0).flush
  if r.inputDenorm then none else project r

theorem operand_eq (w : UInt64) : operand w = unpack64 w := by
  rw [operand,RegisterSource.controls_eq,default_controls]
  simp only [zero_status,Bool.false_eq_true,ite_false,project_zero]

end SemanticFP.UnpackSource

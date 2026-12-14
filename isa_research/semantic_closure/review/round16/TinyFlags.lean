import TinyRound

namespace ExactTiny
open SemanticFP SemanticFPInput

/-- Evaluate the two exception calls in the checked FPRoundBase suffix.
    Specialize to the no-flush, exponent-zero branch before packing or overflow.
    This is a status projection and takes the already computed rounding error. -/
def statusAfter (rows : List Procedure.Row) (error : ℚ) (fpcr : UInt32) (fpsr : Nat) :
    Option StatusSource.Result := do
  let _ ← RoundSource.parse rows
  let under ← if error≠0 ∨ (RegisterSource.controls fpcr).ufcTrap then
    RegisterSource.a64 .underflow fpcr fpsr else some (.a64 fpsr)
  match under with
  | .a64 post => if error≠0 then RegisterSource.a64 .inexact fpcr post else some under
  | _ => some under

theorem exact_status (fpsr : Nat) : statusAfter rowsFPRound 0 0 fpsr=some (.a64 fpsr) := by
  simp [statusAfter,RoundSource.source_parses,RegisterSource.controls_eq,Arm.default_controls]

/-- With UFE set, the underlying source reaches implementation-defined trap
    handling even for exact tiny results. There is no prescribed returned FPSR. -/
theorem exact_ufe (fpsr : Nat) : statusAfter rowsFPRound 0 0x800 fpsr=some .implementationDefinedTrap := by
  have en : (Arm.controls 0x800).ufcTrap=true := rfl
  simp [statusAfter,RoundSource.source_parses,RegisterSource.controls_eq,en,
    RegisterSource.a64_eq,StatusSource.process_eq,StatusSource.bitPosition]
  rfl

theorem inexact_status {error : ℚ} (diff : error≠0) (fpsr : Nat) :
    statusAfter rowsFPRound error 0 fpsr=some (.a64 ((fpsr ||| 8) ||| 16)) := by
  simp [statusAfter,RoundSource.source_parses,diff,RegisterSource.a64_eq,
    StatusSource.process_eq,StatusSource.bitPosition]

theorem exact_ixe (fpsr : Nat) : statusAfter rowsFPRound 0 0x1000 fpsr=some (.a64 fpsr) := by
  have dis : (Arm.controls 0x1000).ufcTrap=false := rfl
  simp [statusAfter,RoundSource.source_parses,RegisterSource.controls_eq,dis]

theorem inexact_ixe {error : ℚ} (diff : error≠0) (fpsr : Nat) :
    statusAfter rowsFPRound error 0x1000 fpsr=some .implementationDefinedTrap := by
  have ue : (4096 : Nat).testBit 11=false := rfl
  have ie : (4096 : Nat).testBit 12=true := rfl
  simp [statusAfter,RoundSource.source_parses,diff,RegisterSource.a64_eq,
    StatusSource.process_eq,StatusSource.bitPosition]
  rfl

#print axioms exact_ufe
#print axioms inexact_status
end ExactTiny

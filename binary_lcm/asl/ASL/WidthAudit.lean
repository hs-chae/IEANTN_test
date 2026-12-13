import ASL.CoreCache

namespace BinaryLCM.ASL.CoreLanguage.WidthAudit
open BinaryLCM.Reference

/-- ASL's 32-bit target is initially zero. Inserting the decoded imm16 in
bits 15 through 0 leaves the upper half of the original W value intact. -/
def insertedW : BitVec 32 := (0#32).extractLsb' 16 16 ++ 2#16

theorem insertedW_eq : insertedW = 2#32 := by decide +kernel

theorem initializedW : Expr.eval frame (.zeros 32) = some ((0#32).zeroExtend 64) :=
  sourceZeros_eq (w := 32) (by decide)

/-- The temporary's 64-bit storage represents the actual 32-bit ASL slice assignment. -/
theorem sliceW (s : Frame) (h : s.tmp "result" = some ((0#32).zeroExtend 64)) :
    Expr.eval s (.insert (.tmp "result") (.lit 2#64) 0 16 32) =
      some (insertedW.zeroExtend 64) := by
  simp only [Expr.eval,h]
  rfl

/-- Execute the original parsed body, arbitrarily varying the incoming architectural
state and jump service. Its sole effect before sequential advance is a W12 write. -/
theorem site20 (d : Decoded) (file : d.file = "movz.xml") (j : Jump) (s : State) :
    exec j d (Local.frozenEnv 20) s = some ((s.writeW 12#5 insertedW).advance) := by
  rw [site_20 d file]
  simp only [cmd20,Cmd.run,Atom.eval,initializedW,Option.bind_eq_bind,Option.bind_some,
    guard, Pure.pure]
  rw [sliceW _ (by rfl)]
  simp [Expr.eval,Frame.bind,Platform.writeRegister32_eq,finish]

#print axioms site20
end BinaryLCM.ASL.CoreLanguage.WidthAudit

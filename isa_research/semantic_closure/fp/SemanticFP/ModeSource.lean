import SemanticFP.Procedure
import SemanticFP.RegisterSource

namespace SemanticFP.ModeSource
open Procedure SemanticFPInput
inductive Mode | even | pos | neg | zero deriving DecidableEq, Repr

private def readMode : String → Reader Mode
  | "FPRounding_TIEEVEN" => pure .even | "FPRounding_POSINF" => pure .pos
  | "FPRounding_NEGINF" => pure .neg | "FPRounding_ZERO" => pure .zero | _ => failure

def parse (w d : List Row) : Option (List Mode) := do
  let _ ← readAll (do
    expect 0 (tokens! "FPRounding FPRoundingMode ( FPCRType fpcr )")
    expect 4 (tokens! "return FPDecodeRounding ( fpcr . RMode ) ;")) w
  readAll (do
    expect 0 (tokens! "FPRounding FPDecodeRounding ( bits ( 2 ) rmode )")
    expect 4 (tokens! "case rmode of")
    ["'00'","'01'","'10'","'11'"].mapM fun key => do
      let value ← one 8 (["when",key] ++ (tokens! "return ? ;"))
      readMode value) d

set_option cbv.maxSteps 2000000
theorem source_parses : parse rowsFPRoundingMode rowsFPDecodeRounding =
    some [.even,.pos,.neg,.zero] := by cbv
def table := (parse rowsFPRoundingMode rowsFPDecodeRounding).get (by rw [source_parses]; rfl)
def decode (fpcr : UInt32) := table[(RegisterSource.controls fpcr).rmode]?

theorem decode_eq (fpcr : UInt32) : decode fpcr =
    ([Mode.even,.pos,.neg,.zero] : List Mode)[fpcr.toNat / 2^22 % 4]? := by
  simp [decode,table,source_parses,RegisterSource.controls_eq,Arm.controls]
theorem default_even : decode 0 = some .even := by rw [decode_eq]; rfl

end SemanticFP.ModeSource

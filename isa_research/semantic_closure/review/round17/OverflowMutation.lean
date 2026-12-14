import OverflowRules

namespace AddOverflow
open SemanticFP SemanticFPInput Procedure
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 6000000

def replace (rows : List Row) (old new : Row) := rows.map fun r => if r=old then new else r

def dropInexact := replace rowsFPRound (12,tokens! "error = 1.0 ;") (12,tokens! "error = 0.0 ;")
def changeException := replace rowsFPRound (12,tokens! "FPProcessException ( FPExc_Overflow , fpcr ) ;")
    (12,tokens! "FPProcessException ( FPExc_Underflow , fpcr ) ;")
def capFinite := replace rowsFPRound (12,tokens! "overflow_to_inf = TRUE ;") (12,tokens! "overflow_to_inf = FALSE ;")

def execute (rows : List Row) (s : Bool) (fpsr : Nat) := (parsePolicy rows).bind fun p => effect p s 0 fpsr

theorem decoded_mutants :
    parsePolicy dropInexact=some ⟨true,.overflow,0⟩ ∧
    parsePolicy changeException=some ⟨true,.underflow,1⟩ ∧
    parsePolicy capFinite=some ⟨false,.overflow,1⟩ := by
  constructor
  · cbv
  constructor <;> cbv

theorem distinguish :
    execute rowsFPRound false 0=some (0x7ff0000000000000,20) ∧
    execute dropInexact false 0=some (0x7ff0000000000000,4) ∧
    execute changeException false 0=some (0x7ff0000000000000,24) ∧
    execute capFinite false 0=some (0x7fefffffffffffff,20) := by
  obtain ⟨a,b,c⟩ := decoded_mutants
  simp [execute,parsed,a,b,c,effect,SpecialSource.encode_eq,RegisterSource.a64_eq,
    StatusSource.process_eq,StatusSource.bitPosition]

end AddOverflow

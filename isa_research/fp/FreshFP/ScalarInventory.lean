import FreshFP.DecodedScalar

namespace FreshFP.Scalar
open FFTCore

def scalarForm : Option Instr → Bool
  | none => false
  | some (.bin _ _ _ _ doubleLane) => !doubleLane
  | some _ => true

/-- The contiguous suffix consists precisely of fftw_output, mt_compute and its four callees. -/
theorem scalarOpcodeInventory :
    ops.size = 572 ∧ (ops.extract 17 572).size = 555 ∧
    (ops.extract 17 572).all scalarForm = true := by
  rw [checkedTable]
  decide +kernel

end FreshFP.Scalar

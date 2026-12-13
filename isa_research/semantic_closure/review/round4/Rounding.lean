import SemanticFP.OperandAccuracy
import SemanticFP.Arithmetic

namespace RoundFour.Rounding
open FreshFP SemanticFP SemanticFP.Arm

/-- 1 + 2^-53 is the midpoint between two normal binary64 words. The
    actually returned even word is 1, and the inexact indicator is set. -/
theorem positive_midpoint :
    admissible .add 0x3ff0000000000000 0x3ca0000000000000 ∧
    sourceBinary .add 0x3ff0000000000000 0x3ca0000000000000 =
      some (0x3ff0000000000000,true) ∧
    ProducedWord .add 0x3ff0000000000000 0x3ca0000000000000 := by
  have actual : FreshFP.Float64.operate .add 0x3ff0000000000000 0x3ca0000000000000 =
      some (0x3ff0000000000000,true) := by decide +kernel
  rw [operate_eq_reference] at actual
  have admitted := (admitted_iff_return .add _ _).mpr ⟨_,actual⟩
  exact ⟨admitted,(binary_source_agrees ..).symm.trans actual,produced_word _ _ _ admitted⟩

theorem negative_zero_and_sticky :
    sourceBinary .add 0x8000000000000000 0x8000000000000000 = some (0x8000000000000000,false) ∧
    RegisterSource.inexactFPSR 3 true = 19 ∧ RegisterSource.inexactFPSR 19 false = 19 := by
  have actual : FreshFP.Float64.operate .add 0x8000000000000000 0x8000000000000000 =
      some (0x8000000000000000,false) := by decide +kernel
  rw [operate_eq_reference,binary_source_agrees] at actual
  exact ⟨actual,(RegisterSource.inexact_eq ..).trans rfl,(RegisterSource.inexact_eq ..).trans rfl⟩

theorem excluded_subnormal : ¬ admissible .add 1 0 := by
  rintro ⟨a,b,h,_,_⟩
  have bad : unpack64 1 = none := by rfl
  rw [bad] at h
  contradiction

#print axioms positive_midpoint
#print axioms negative_zero_and_sticky
#print axioms excluded_subnormal
end RoundFour.Rounding

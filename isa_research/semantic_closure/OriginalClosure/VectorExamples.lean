import OriginalClosure.VectorExecute

namespace OriginalClosure.Vector
open SemanticFP

private def one : UInt64 := 0x3ff0000000000000
private def halfUlp : UInt64 := 0x3ca0000000000000

private theorem sum_exact : Arm.sourceBinary .add one one=some (0x4000000000000000,false) := by
  rw [←Arm.binary_source_agrees]
  change Arm.binary64 (translate FreshFP.Float64.BinOp.add) one one=_
  rw [←operate_eq_reference]
  decide +kernel

private theorem sum_rounds : Arm.sourceBinary .add one halfUlp=some (one,true) := by
  rw [←Arm.binary_source_agrees]
  change Arm.binary64 (translate FreshFP.Float64.BinOp.add) one halfUlp=_
  rw [←operate_eq_reference]
  decide +kernel

/-- Either lane alone can raise the sticky inexact flag; arbitrary initial destination
    bits and the independently chosen upper-register policy cannot erase that effect. -/
theorem each_lane_inexact (seed : BitVec 128) (status : Nat) :
    loop .add 2 (packed one one) (packed one halfUlp) seed status=
      some (packed 0x4000000000000000 one,status ||| 16) ∧
    loop .add 2 (packed one one) (packed halfUlp one) seed status=
      some (packed one 0x4000000000000000,status ||| 16) := by
  simp [loop_two,operator,sum_exact,sum_rounds,RegisterSource.inexact_eq,Arm.updateFPSR]

end OriginalClosure.Vector

import ScalarProcess.Blocks.B0
import ScalarProcess.Blocks.B1
import ScalarProcess.Blocks.B2
import ScalarProcess.Blocks.B3
import ScalarProcess.Blocks.B4
import ScalarProcess.Blocks.B5
import ScalarProcess.Blocks.B6
import ScalarProcess.Blocks.B7
import ScalarProcess.Blocks.B8
import ScalarProcess.Blocks.B9
import ScalarProcess.Blocks.B10
import ScalarProcess.Blocks.B11
import ScalarProcess.Blocks.B12
import ScalarProcess.Blocks.B13
import ScalarProcess.Blocks.B14
import ScalarProcess.Blocks.B15
import ScalarProcess.Blocks.B16
import ScalarProcess.Blocks.B17
import ScalarProcess.Blocks.B18
import ScalarProcess.Blocks.B19
import ScalarProcess.Blocks.B20
import ScalarProcess.Blocks.B21
import ScalarProcess.Blocks.B22
import ScalarProcess.Blocks.B23
import ScalarProcess.Blocks.B24
import ScalarProcess.Blocks.B25
import ScalarProcess.Blocks.B26
import ScalarProcess.Blocks.B27
import ScalarProcess.Blocks.B28
import ScalarProcess.Blocks.B29
import ScalarProcess.Blocks.B30
import ScalarProcess.Blocks.B31
import ScalarProcess.Blocks.B32
import ScalarProcess.Blocks.B33
import ScalarProcess.Blocks.B34
import ScalarProcess.Blocks.B35
import ScalarProcess.Blocks.B36
import ScalarProcess.Blocks.B37
import ScalarProcess.Blocks.B38
import ScalarProcess.Blocks.B39

namespace ScalarProcess
open FreshFP FFTCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def state5411 := Block18.s5411
def state5415 := Block19.s5415
def state10810 := Block38.s10810
def state10814 := Block39.s10814
theorem stage0 : trace Scalar.ops 5411 initial = some state5411 := by
  rw [Scalar.checkedTable]
  refine append _ 288 5123 _ _ _ Block0.verified ?_
  refine append _ 288 4835 _ _ _ Block1.verified ?_
  refine append _ 288 4547 _ _ _ Block2.verified ?_
  refine append _ 288 4259 _ _ _ Block3.verified ?_
  refine append _ 288 3971 _ _ _ Block4.verified ?_
  refine append _ 288 3683 _ _ _ Block5.verified ?_
  refine append _ 288 3395 _ _ _ Block6.verified ?_
  refine append _ 288 3107 _ _ _ Block7.verified ?_
  refine append _ 288 2819 _ _ _ Block8.verified ?_
  refine append _ 288 2531 _ _ _ Block9.verified ?_
  refine append _ 288 2243 _ _ _ Block10.verified ?_
  refine append _ 288 1955 _ _ _ Block11.verified ?_
  refine append _ 288 1667 _ _ _ Block12.verified ?_
  refine append _ 288 1379 _ _ _ Block13.verified ?_
  refine append _ 288 1091 _ _ _ Block14.verified ?_
  refine append _ 288 803 _ _ _ Block15.verified ?_
  refine append _ 288 515 _ _ _ Block16.verified ?_
  refine append _ 288 227 _ _ _ Block17.verified ?_
  exact Block18.verified
theorem stage1 : trace Scalar.ops 4 state5411 = some state5415 := by
  rw [Scalar.checkedTable]
  exact Block19.verified
theorem stage2 : trace Scalar.ops 5395 state5415 = some state10810 := by
  rw [Scalar.checkedTable]
  refine append _ 273 5122 _ _ _ Block20.verified ?_
  refine append _ 288 4834 _ _ _ Block21.verified ?_
  refine append _ 288 4546 _ _ _ Block22.verified ?_
  refine append _ 288 4258 _ _ _ Block23.verified ?_
  refine append _ 288 3970 _ _ _ Block24.verified ?_
  refine append _ 288 3682 _ _ _ Block25.verified ?_
  refine append _ 288 3394 _ _ _ Block26.verified ?_
  refine append _ 288 3106 _ _ _ Block27.verified ?_
  refine append _ 288 2818 _ _ _ Block28.verified ?_
  refine append _ 288 2530 _ _ _ Block29.verified ?_
  refine append _ 288 2242 _ _ _ Block30.verified ?_
  refine append _ 288 1954 _ _ _ Block31.verified ?_
  refine append _ 288 1666 _ _ _ Block32.verified ?_
  refine append _ 288 1378 _ _ _ Block33.verified ?_
  refine append _ 288 1090 _ _ _ Block34.verified ?_
  refine append _ 288 802 _ _ _ Block35.verified ?_
  refine append _ 288 514 _ _ _ Block36.verified ?_
  refine append _ 288 226 _ _ _ Block37.verified ?_
  exact Block38.verified
theorem stage3 : trace Scalar.ops 4 state10810 = some state10814 := by
  rw [Scalar.checkedTable]
  exact Block39.verified

end ScalarProcess

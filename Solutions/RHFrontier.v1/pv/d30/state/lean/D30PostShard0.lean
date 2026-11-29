/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StatePostprocess
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.D30.Postprocess.Data
-- These are kernel-only postprocessing facts. They are not a new C checker.
theorem b2 : block 100 2 (0,0) = some (98660431313,36) := by decide +kernel
theorem b402 : block 100 402 (403824805404,98) = some (501652114729,114) := by decide +kernel
theorem b802 : block 100 802 (792729021677,162) = some (897231214955,178) := by decide +kernel
theorem b1202 : block 100 1202 (1200337075719,223) = some (1307395838478,238) := by decide +kernel
theorem b1602 : block 100 1602 (1604850762488,280) = some (1712267727152,295) := by decide +kernel
theorem b2002 : block 100 2002 (1994451573530,333) = some (2101925803946,348) := by decide +kernel
theorem b2402 : block 100 2402 (2420349486480,392) = some (2498367890302,402) := by decide +kernel
theorem b2802 : block 100 2802 (2821743006925,443) = some (2913224572209,455) := by decide +kernel
theorem b3202 : block 100 3202 (3179530318858,489) = some (3276557450654,501) := by decide +kernel
theorem b3602 : block 100 3602 (3598321706818,541) = some (3713166899706,555) := by decide +kernel
theorem b4002 : block 100 4002 (3997972973735,590) = some (4114951825906,605) := by decide +kernel
theorem b4402 : block 100 4402 (4399003397026,639) = some (4495619423536,651) := by decide +kernel
theorem b4802 : block 100 4802 (4808106459362,688) = some (4867515333113,695) := by decide +kernel
theorem b5202 : block 100 5202 (5198552594429,735) = some (5284217621899,745) := by decide +kernel
theorem b5602 : block 100 5602 (5598250400264,782) = some (5710590041793,795) := by decide +kernel
theorem b6002 : block 100 6002 (5988114916115,827) = some (6101329062106,840) := by decide +kernel
theorem b6402 : block 100 6402 (6437910035896,879) = some (6508094272638,887) := by decide +kernel
theorem b6802 : block 100 6802 (6799706022246,921) = some (6913052963280,935) := by decide +kernel
theorem b7202 : block 100 7202 (7196544622042,967) = some (7294305543699,978) := by decide +kernel
theorem b7602 : block 100 7602 (7606450036316,1013) = some (7713767566146,1025) := by decide +kernel
theorem b8002 : block 100 8002 (7987287816173,1056) = some (8095222259167,1068) := by decide +kernel
theorem b8402 : block 100 8402 (8384504355874,1101) = some (8465878180416,1110) := by decide +kernel
theorem b8802 : block 100 8802 (8783169749946,1145) = some (8901307680532,1158) := by decide +kernel
theorem b9202 : block 100 9202 (9192865881870,1190) = some (9293319935033,1201) := by decide +kernel
theorem b9602 : block 100 9602 (9609087342821,1236) = some (9719184887201,1248) := by decide +kernel
theorem b10002 : block 100 10002 (10013396660197,1280) = some (10114775259972,1291) := by decide +kernel
theorem b10402 : block 100 10402 (10433375863220,1326) = some (10535186672011,1337) := by decide +kernel
theorem b10802 : block 100 10802 (10818053416235,1368) = some (10910983472617,1378) := by decide +kernel
theorem b11202 : block 100 11202 (11199619903830,1409) = some (11292910176920,1419) := by decide +kernel
theorem b11602 : block 100 11602 (11577962357979,1450) = some (11662240602082,1459) := by decide +kernel
end RHFrontier.D30.Postprocess.Data

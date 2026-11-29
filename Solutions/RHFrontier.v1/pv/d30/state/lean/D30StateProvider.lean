/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StatePartial
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace RHFrontier.D30.State
open Psi2 Psi2.Run Psi2.Source

/-- A dynamic word witness from a prefix of the existing source-checking trace.
No ledger value or desired mathematical bound is supplied by this definition. -/
def SourceProjection (n : Nat) (words : Nat × Nat) : Prop :=
  ∃ fuel, chunk (n-1) fuel 2 (0,0) = some words

theorem projection_values {n : Nat} {words : Nat × Nat} (hn : 2 ≤ n)
    (projection : SourceProjection n words) : words = ledger n := by
  rcases projection with ⟨fuel, run⟩
  have hs := (checkBlock_spec (n-1) 2 (by decide) (chunk_spec run).1).1
  have he : 2+(n-1)-1 = n := by omega
  simpa only [he] using hs

theorem projection_source_trace {n : Nat} {words : Nat × Nat} (hn : 2 ≤ n)
    (projection : SourceProjection n words) : SourceTrace 2 (0,0) (n+1) words := by
  rcases projection with ⟨fuel, run⟩
  have hs := chunk_source_trace run
  have he : 2+(n-1) = n+1 := by omega
  simpa only [he] using hs

/-- The original120 accepted blocks, composed without new numerical assumptions. -/
theorem all_source_cells : chunk 11999 12994 2 (0,0) = some (11976505054794,1493) :=
  let c202 : chunk 200 12994 2 (0,0) = some (206145856019,60) :=
    chunk_append (a := 100) (b := 100) (f := 12994) (n := 2) Psi2.Verified.b2 Psi2.Verified.b102
  let c302 : chunk 300 12994 2 (0,0) = some (299232334212,79) :=
    chunk_append (a := 200) (b := 100) (f := 12994) (n := 2) c202 Psi2.Verified.b202
  let c402 : chunk 400 12994 2 (0,0) = some (403824805404,98) :=
    chunk_append (a := 300) (b := 100) (f := 12994) (n := 2) c302 Psi2.Verified.b302
  let c502 : chunk 500 12994 2 (0,0) = some (501652114729,114) :=
    chunk_append (a := 400) (b := 100) (f := 12994) (n := 2) c402 Psi2.Verified.b402
  let c602 : chunk 600 12994 2 (0,0) = some (600306025773,131) :=
    chunk_append (a := 500) (b := 100) (f := 12994) (n := 2) c502 Psi2.Verified.b502
  let c702 : chunk 700 12994 2 (0,0) = some (705556771326,148) :=
    chunk_append (a := 600) (b := 100) (f := 12994) (n := 2) c602 Psi2.Verified.b602
  let c802 : chunk 800 12994 2 (0,0) = some (792729021677,162) :=
    chunk_append (a := 700) (b := 100) (f := 12994) (n := 2) c702 Psi2.Verified.b702
  let c902 : chunk 900 12994 2 (0,0) = some (897231214955,178) :=
    chunk_append (a := 800) (b := 100) (f := 12994) (n := 2) c802 Psi2.Verified.b802
  let c1002 : chunk 1000 12994 2 (0,0) = some (996680908684,193) :=
    chunk_append (a := 900) (b := 100) (f := 12994) (n := 2) c902 Psi2.Verified.b902
  let c1102 : chunk 1100 12994 2 (0,0) = some (1108697507200,210) :=
    chunk_append (a := 1000) (b := 100) (f := 12994) (n := 2) c1002 Psi2.Verified.b1002
  let c1202 : chunk 1200 12994 2 (0,0) = some (1200337075719,223) :=
    chunk_append (a := 1100) (b := 100) (f := 12994) (n := 2) c1102 Psi2.Verified.b1102
  let c1302 : chunk 1300 12994 2 (0,0) = some (1307395838478,238) :=
    chunk_append (a := 1200) (b := 100) (f := 12994) (n := 2) c1202 Psi2.Verified.b1202
  let c1402 : chunk 1400 12994 2 (0,0) = some (1385449193584,250) :=
    chunk_append (a := 1300) (b := 100) (f := 12994) (n := 2) c1302 Psi2.Verified.b1302
  let c1502 : chunk 1500 12994 2 (0,0) = some (1509279253795,267) :=
    chunk_append (a := 1400) (b := 100) (f := 12994) (n := 2) c1402 Psi2.Verified.b1402
  let c1602 : chunk 1600 12994 2 (0,0) = some (1604850762488,280) :=
    chunk_append (a := 1500) (b := 100) (f := 12994) (n := 2) c1502 Psi2.Verified.b1502
  let c1702 : chunk 1700 12994 2 (0,0) = some (1712267727152,295) :=
    chunk_append (a := 1600) (b := 100) (f := 12994) (n := 2) c1602 Psi2.Verified.b1602
  let c1802 : chunk 1800 12994 2 (0,0) = some (1809383475213,308) :=
    chunk_append (a := 1700) (b := 100) (f := 12994) (n := 2) c1702 Psi2.Verified.b1702
  let c1902 : chunk 1900 12994 2 (0,0) = some (1903488829598,321) :=
    chunk_append (a := 1800) (b := 100) (f := 12994) (n := 2) c1802 Psi2.Verified.b1802
  let c2002 : chunk 2000 12994 2 (0,0) = some (1994451573530,333) :=
    chunk_append (a := 1900) (b := 100) (f := 12994) (n := 2) c1902 Psi2.Verified.b1902
  let c2102 : chunk 2100 12994 2 (0,0) = some (2101925803946,348) :=
    chunk_append (a := 2000) (b := 100) (f := 12994) (n := 2) c2002 Psi2.Verified.b2002
  let c2202 : chunk 2200 12994 2 (0,0) = some (2182273614567,360) :=
    chunk_append (a := 2100) (b := 100) (f := 12994) (n := 2) c2102 Psi2.Verified.b2102
  let c2302 : chunk 2300 12994 2 (0,0) = some (2301916421018,376) :=
    chunk_append (a := 2200) (b := 100) (f := 12994) (n := 2) c2202 Psi2.Verified.b2202
  let c2402 : chunk 2400 12994 2 (0,0) = some (2420349486480,392) :=
    chunk_append (a := 2300) (b := 100) (f := 12994) (n := 2) c2302 Psi2.Verified.b2302
  let c2502 : chunk 2500 12994 2 (0,0) = some (2498367890302,402) :=
    chunk_append (a := 2400) (b := 100) (f := 12994) (n := 2) c2402 Psi2.Verified.b2402
  let c2602 : chunk 2600 12994 2 (0,0) = some (2584652354741,413) :=
    chunk_append (a := 2500) (b := 100) (f := 12994) (n := 2) c2502 Psi2.Verified.b2502
  let c2702 : chunk 2700 12994 2 (0,0) = some (2702944604336,428) :=
    chunk_append (a := 2600) (b := 100) (f := 12994) (n := 2) c2602 Psi2.Verified.b2602
  let c2802 : chunk 2800 12994 2 (0,0) = some (2821743006925,443) :=
    chunk_append (a := 2700) (b := 100) (f := 12994) (n := 2) c2702 Psi2.Verified.b2702
  let c2902 : chunk 2900 12994 2 (0,0) = some (2913224572209,455) :=
    chunk_append (a := 2800) (b := 100) (f := 12994) (n := 2) c2802 Psi2.Verified.b2802
  let c3002 : chunk 3000 12994 2 (0,0) = some (3009101339927,467) :=
    chunk_append (a := 2900) (b := 100) (f := 12994) (n := 2) c2902 Psi2.Verified.b2902
  let c3102 : chunk 3100 12994 2 (0,0) = some (3097355762491,478) :=
    chunk_append (a := 3000) (b := 100) (f := 12994) (n := 2) c3002 Psi2.Verified.b3002
  let c3202 : chunk 3200 12994 2 (0,0) = some (3179530318858,489) :=
    chunk_append (a := 3100) (b := 100) (f := 12994) (n := 2) c3102 Psi2.Verified.b3102
  let c3302 : chunk 3300 12994 2 (0,0) = some (3276557450654,501) :=
    chunk_append (a := 3200) (b := 100) (f := 12994) (n := 2) c3202 Psi2.Verified.b3202
  let c3402 : chunk 3400 12994 2 (0,0) = some (3390177882542,515) :=
    chunk_append (a := 3300) (b := 100) (f := 12994) (n := 2) c3302 Psi2.Verified.b3302
  let c3502 : chunk 3500 12994 2 (0,0) = some (3483879586056,527) :=
    chunk_append (a := 3400) (b := 100) (f := 12994) (n := 2) c3402 Psi2.Verified.b3402
  let c3602 : chunk 3600 12994 2 (0,0) = some (3598321706818,541) :=
    chunk_append (a := 3500) (b := 100) (f := 12994) (n := 2) c3502 Psi2.Verified.b3502
  let c3702 : chunk 3700 12994 2 (0,0) = some (3713166899706,555) :=
    chunk_append (a := 3600) (b := 100) (f := 12994) (n := 2) c3602 Psi2.Verified.b3602
  let c3802 : chunk 3800 12994 2 (0,0) = some (3807813534112,567) :=
    chunk_append (a := 3700) (b := 100) (f := 12994) (n := 2) c3702 Psi2.Verified.b3702
  let c3902 : chunk 3900 12994 2 (0,0) = some (3898625056859,578) :=
    chunk_append (a := 3800) (b := 100) (f := 12994) (n := 2) c3802 Psi2.Verified.b3802
  let c4002 : chunk 4000 12994 2 (0,0) = some (3997972973735,590) :=
    chunk_append (a := 3900) (b := 100) (f := 12994) (n := 2) c3902 Psi2.Verified.b3902
  let c4102 : chunk 4100 12994 2 (0,0) = some (4114951825906,605) :=
    chunk_append (a := 4000) (b := 100) (f := 12994) (n := 2) c4002 Psi2.Verified.b4002
  let c4202 : chunk 4200 12994 2 (0,0) = some (4198256903828,615) :=
    chunk_append (a := 4100) (b := 100) (f := 12994) (n := 2) c4102 Psi2.Verified.b4102
  let c4302 : chunk 4300 12994 2 (0,0) = some (4323583080146,630) :=
    chunk_append (a := 4200) (b := 100) (f := 12994) (n := 2) c4202 Psi2.Verified.b4202
  let c4402 : chunk 4400 12994 2 (0,0) = some (4399003397026,639) :=
    chunk_append (a := 4300) (b := 100) (f := 12994) (n := 2) c4302 Psi2.Verified.b4302
  let c4502 : chunk 4500 12994 2 (0,0) = some (4495619423536,651) :=
    chunk_append (a := 4400) (b := 100) (f := 12994) (n := 2) c4402 Psi2.Verified.b4402
  let c4602 : chunk 4600 12994 2 (0,0) = some (4596688022088,663) :=
    chunk_append (a := 4500) (b := 100) (f := 12994) (n := 2) c4502 Psi2.Verified.b4502
  let c4702 : chunk 4700 12994 2 (0,0) = some (4698024627919,675) :=
    chunk_append (a := 4600) (b := 100) (f := 12994) (n := 2) c4602 Psi2.Verified.b4602
  let c4802 : chunk 4800 12994 2 (0,0) = some (4808106459362,688) :=
    chunk_append (a := 4700) (b := 100) (f := 12994) (n := 2) c4702 Psi2.Verified.b4702
  let c4902 : chunk 4900 12994 2 (0,0) = some (4867515333113,695) :=
    chunk_append (a := 4800) (b := 100) (f := 12994) (n := 2) c4802 Psi2.Verified.b4802
  let c5002 : chunk 5000 12994 2 (0,0) = some (4997959674876,711) :=
    chunk_append (a := 4900) (b := 100) (f := 12994) (n := 2) c4902 Psi2.Verified.b4902
  let c5102 : chunk 5100 12994 2 (0,0) = some (5113077098659,725) :=
    chunk_append (a := 5000) (b := 100) (f := 12994) (n := 2) c5002 Psi2.Verified.b5002
  let c5202 : chunk 5200 12994 2 (0,0) = some (5198552594429,735) :=
    chunk_append (a := 5100) (b := 100) (f := 12994) (n := 2) c5102 Psi2.Verified.b5102
  let c5302 : chunk 5300 12994 2 (0,0) = some (5284217621899,745) :=
    chunk_append (a := 5200) (b := 100) (f := 12994) (n := 2) c5202 Psi2.Verified.b5202
  let c5402 : chunk 5400 12994 2 (0,0) = some (5374361258742,756) :=
    chunk_append (a := 5300) (b := 100) (f := 12994) (n := 2) c5302 Psi2.Verified.b5302
  let c5502 : chunk 5500 12994 2 (0,0) = some (5494802383558,770) :=
    chunk_append (a := 5400) (b := 100) (f := 12994) (n := 2) c5402 Psi2.Verified.b5402
  let c5602 : chunk 5600 12994 2 (0,0) = some (5598250400264,782) :=
    chunk_append (a := 5500) (b := 100) (f := 12994) (n := 2) c5502 Psi2.Verified.b5502
  let c5702 : chunk 5700 12994 2 (0,0) = some (5710590041793,795) :=
    chunk_append (a := 5600) (b := 100) (f := 12994) (n := 2) c5602 Psi2.Verified.b5602
  let c5802 : chunk 5800 12994 2 (0,0) = some (5797168498849,805) :=
    chunk_append (a := 5700) (b := 100) (f := 12994) (n := 2) c5702 Psi2.Verified.b5702
  let c5902 : chunk 5900 12994 2 (0,0) = some (5927283193020,820) :=
    chunk_append (a := 5800) (b := 100) (f := 12994) (n := 2) c5802 Psi2.Verified.b5802
  let c6002 : chunk 6000 12994 2 (0,0) = some (5988114916115,827) :=
    chunk_append (a := 5900) (b := 100) (f := 12994) (n := 2) c5902 Psi2.Verified.b5902
  let c6102 : chunk 6100 12994 2 (0,0) = some (6101329062106,840) :=
    chunk_append (a := 6000) (b := 100) (f := 12994) (n := 2) c6002 Psi2.Verified.b6002
  let c6202 : chunk 6200 12994 2 (0,0) = some (6188574929371,850) :=
    chunk_append (a := 6100) (b := 100) (f := 12994) (n := 2) c6102 Psi2.Verified.b6102
  let c6302 : chunk 6300 12994 2 (0,0) = some (6315317229408,865) :=
    chunk_append (a := 6200) (b := 100) (f := 12994) (n := 2) c6202 Psi2.Verified.b6202
  let c6402 : chunk 6400 12994 2 (0,0) = some (6437910035896,879) :=
    chunk_append (a := 6300) (b := 100) (f := 12994) (n := 2) c6302 Psi2.Verified.b6302
  let c6502 : chunk 6500 12994 2 (0,0) = some (6508094272638,887) :=
    chunk_append (a := 6400) (b := 100) (f := 12994) (n := 2) c6402 Psi2.Verified.b6402
  let c6602 : chunk 6600 12994 2 (0,0) = some (6605869180858,899) :=
    chunk_append (a := 6500) (b := 100) (f := 12994) (n := 2) c6502 Psi2.Verified.b6502
  let c6702 : chunk 6700 12994 2 (0,0) = some (6702713051881,910) :=
    chunk_append (a := 6600) (b := 100) (f := 12994) (n := 2) c6602 Psi2.Verified.b6602
  let c6802 : chunk 6800 12994 2 (0,0) = some (6799706022246,921) :=
    chunk_append (a := 6700) (b := 100) (f := 12994) (n := 2) c6702 Psi2.Verified.b6702
  let c6902 : chunk 6900 12994 2 (0,0) = some (6913052963280,935) :=
    chunk_append (a := 6800) (b := 100) (f := 12994) (n := 2) c6802 Psi2.Verified.b6802
  let c7002 : chunk 7000 12994 2 (0,0) = some (7036923634644,949) :=
    chunk_append (a := 6900) (b := 100) (f := 12994) (n := 2) c6902 Psi2.Verified.b6902
  let c7102 : chunk 7100 12994 2 (0,0) = some (7107802194988,957) :=
    chunk_append (a := 7000) (b := 100) (f := 12994) (n := 2) c7002 Psi2.Verified.b7002
  let c7202 : chunk 7200 12994 2 (0,0) = some (7196544622042,967) :=
    chunk_append (a := 7100) (b := 100) (f := 12994) (n := 2) c7102 Psi2.Verified.b7102
  let c7302 : chunk 7300 12994 2 (0,0) = some (7294305543699,978) :=
    chunk_append (a := 7200) (b := 100) (f := 12994) (n := 2) c7202 Psi2.Verified.b7202
  let c7402 : chunk 7400 12994 2 (0,0) = some (7374415740176,987) :=
    chunk_append (a := 7300) (b := 100) (f := 12994) (n := 2) c7302 Psi2.Verified.b7302
  let c7502 : chunk 7500 12994 2 (0,0) = some (7472506211765,998) :=
    chunk_append (a := 7400) (b := 100) (f := 12994) (n := 2) c7402 Psi2.Verified.b7402
  let c7602 : chunk 7600 12994 2 (0,0) = some (7606450036316,1013) :=
    chunk_append (a := 7500) (b := 100) (f := 12994) (n := 2) c7502 Psi2.Verified.b7502
  let c7702 : chunk 7700 12994 2 (0,0) = some (7713767566146,1025) :=
    chunk_append (a := 7600) (b := 100) (f := 12994) (n := 2) c7602 Psi2.Verified.b7602
  let c7802 : chunk 7800 12994 2 (0,0) = some (7803317076212,1035) :=
    chunk_append (a := 7700) (b := 100) (f := 12994) (n := 2) c7702 Psi2.Verified.b7702
  let c7902 : chunk 7900 12994 2 (0,0) = some (7901979811897,1046) :=
    chunk_append (a := 7800) (b := 100) (f := 12994) (n := 2) c7802 Psi2.Verified.b7802
  let c8002 : chunk 8000 12994 2 (0,0) = some (7987287816173,1056) :=
    chunk_append (a := 7900) (b := 100) (f := 12994) (n := 2) c7902 Psi2.Verified.b7902
  let c8102 : chunk 8100 12994 2 (0,0) = some (8095222259167,1068) :=
    chunk_append (a := 8000) (b := 100) (f := 12994) (n := 2) c8002 Psi2.Verified.b8002
  let c8202 : chunk 8200 12994 2 (0,0) = some (8176969400326,1078) :=
    chunk_append (a := 8100) (b := 100) (f := 12994) (n := 2) c8102 Psi2.Verified.b8102
  let c8302 : chunk 8300 12994 2 (0,0) = some (8303228867054,1092) :=
    chunk_append (a := 8200) (b := 100) (f := 12994) (n := 2) c8202 Psi2.Verified.b8202
  let c8402 : chunk 8400 12994 2 (0,0) = some (8384504355874,1101) :=
    chunk_append (a := 8300) (b := 100) (f := 12994) (n := 2) c8302 Psi2.Verified.b8302
  let c8502 : chunk 8500 12994 2 (0,0) = some (8465878180416,1110) :=
    chunk_append (a := 8400) (b := 100) (f := 12994) (n := 2) c8402 Psi2.Verified.b8402
  let c8602 : chunk 8600 12994 2 (0,0) = some (8565473697872,1121) :=
    chunk_append (a := 8500) (b := 100) (f := 12994) (n := 2) c8502 Psi2.Verified.b8502
  let c8702 : chunk 8700 12994 2 (0,0) = some (8683333924854,1134) :=
    chunk_append (a := 8600) (b := 100) (f := 12994) (n := 2) c8602 Psi2.Verified.b8602
  let c8802 : chunk 8800 12994 2 (0,0) = some (8783169749946,1145) :=
    chunk_append (a := 8700) (b := 100) (f := 12994) (n := 2) c8702 Psi2.Verified.b8702
  let c8902 : chunk 8900 12994 2 (0,0) = some (8901307680532,1158) :=
    chunk_append (a := 8800) (b := 100) (f := 12994) (n := 2) c8802 Psi2.Verified.b8802
  let c9002 : chunk 9000 12994 2 (0,0) = some (8992310659586,1168) :=
    chunk_append (a := 8900) (b := 100) (f := 12994) (n := 2) c8902 Psi2.Verified.b8902
  let c9102 : chunk 9100 12994 2 (0,0) = some (9083405868936,1178) :=
    chunk_append (a := 9000) (b := 100) (f := 12994) (n := 2) c9002 Psi2.Verified.b9002
  let c9202 : chunk 9200 12994 2 (0,0) = some (9192865881870,1190) :=
    chunk_append (a := 9100) (b := 100) (f := 12994) (n := 2) c9102 Psi2.Verified.b9102
  let c9302 : chunk 9300 12994 2 (0,0) = some (9293319935033,1201) :=
    chunk_append (a := 9200) (b := 100) (f := 12994) (n := 2) c9202 Psi2.Verified.b9202
  let c9402 : chunk 9400 12994 2 (0,0) = some (9393895296352,1212) :=
    chunk_append (a := 9300) (b := 100) (f := 12994) (n := 2) c9302 Psi2.Verified.b9302
  let c9502 : chunk 9500 12994 2 (0,0) = some (9535774055537,1228) :=
    chunk_append (a := 9400) (b := 100) (f := 12994) (n := 2) c9402 Psi2.Verified.b9402
  let c9602 : chunk 9600 12994 2 (0,0) = some (9609087342821,1236) :=
    chunk_append (a := 9500) (b := 100) (f := 12994) (n := 2) c9502 Psi2.Verified.b9502
  let c9702 : chunk 9700 12994 2 (0,0) = some (9719184887201,1248) :=
    chunk_append (a := 9600) (b := 100) (f := 12994) (n := 2) c9602 Psi2.Verified.b9602
  let c9802 : chunk 9800 12994 2 (0,0) = some (9820225124478,1259) :=
    chunk_append (a := 9700) (b := 100) (f := 12994) (n := 2) c9702 Psi2.Verified.b9702
  let c9902 : chunk 9900 12994 2 (0,0) = some (9939762099737,1272) :=
    chunk_append (a := 9800) (b := 100) (f := 12994) (n := 2) c9802 Psi2.Verified.b9802
  let c10002 : chunk 10000 12994 2 (0,0) = some (10013396660197,1280) :=
    chunk_append (a := 9900) (b := 100) (f := 12994) (n := 2) c9902 Psi2.Verified.b9902
  let c10102 : chunk 10100 12994 2 (0,0) = some (10114775259972,1291) :=
    chunk_append (a := 10000) (b := 100) (f := 12994) (n := 2) c10002 Psi2.Verified.b10002
  let c10202 : chunk 10200 12994 2 (0,0) = some (10230095056698,1304) :=
    chunk_append (a := 10100) (b := 100) (f := 12994) (n := 2) c10102 Psi2.Verified.b10102
  let c10302 : chunk 10300 12994 2 (0,0) = some (10331688869959,1315) :=
    chunk_append (a := 10200) (b := 100) (f := 12994) (n := 2) c10202 Psi2.Verified.b10202
  let c10402 : chunk 10400 12994 2 (0,0) = some (10433375863220,1326) :=
    chunk_append (a := 10300) (b := 100) (f := 12994) (n := 2) c10302 Psi2.Verified.b10302
  let c10502 : chunk 10500 12994 2 (0,0) = some (10535186672011,1337) :=
    chunk_append (a := 10400) (b := 100) (f := 12994) (n := 2) c10402 Psi2.Verified.b10402
  let c10602 : chunk 10600 12994 2 (0,0) = some (10609305832911,1345) :=
    chunk_append (a := 10500) (b := 100) (f := 12994) (n := 2) c10502 Psi2.Verified.b10502
  let c10702 : chunk 10700 12994 2 (0,0) = some (10715945398056,1357) :=
    chunk_append (a := 10600) (b := 100) (f := 12994) (n := 2) c10602 Psi2.Verified.b10602
  let c10802 : chunk 10800 12994 2 (0,0) = some (10818053416235,1368) :=
    chunk_append (a := 10700) (b := 100) (f := 12994) (n := 2) c10702 Psi2.Verified.b10702
  let c10902 : chunk 10900 12994 2 (0,0) = some (10910983472617,1378) :=
    chunk_append (a := 10800) (b := 100) (f := 12994) (n := 2) c10802 Psi2.Verified.b10802
  let c11002 : chunk 11000 12994 2 (0,0) = some (11003996757355,1388) :=
    chunk_append (a := 10900) (b := 100) (f := 12994) (n := 2) c10902 Psi2.Verified.b10902
  let c11102 : chunk 11100 12994 2 (0,0) = some (11097107269081,1398) :=
    chunk_append (a := 11000) (b := 100) (f := 12994) (n := 2) c11002 Psi2.Verified.b11002
  let c11202 : chunk 11200 12994 2 (0,0) = some (11199619903830,1409) :=
    chunk_append (a := 11100) (b := 100) (f := 12994) (n := 2) c11102 Psi2.Verified.b11102
  let c11302 : chunk 11300 12994 2 (0,0) = some (11292910176920,1419) :=
    chunk_append (a := 11200) (b := 100) (f := 12994) (n := 2) c11202 Psi2.Verified.b11202
  let c11402 : chunk 11400 12994 2 (0,0) = some (11386282160562,1429) :=
    chunk_append (a := 11300) (b := 100) (f := 12994) (n := 2) c11302 Psi2.Verified.b11302
  let c11502 : chunk 11500 12994 2 (0,0) = some (11493767667058,1441) :=
    chunk_append (a := 11400) (b := 100) (f := 12994) (n := 2) c11402 Psi2.Verified.b11402
  let c11602 : chunk 11600 12994 2 (0,0) = some (11577962357979,1450) :=
    chunk_append (a := 11500) (b := 100) (f := 12994) (n := 2) c11502 Psi2.Verified.b11502
  let c11702 : chunk 11700 12994 2 (0,0) = some (11662240602082,1459) :=
    chunk_append (a := 11600) (b := 100) (f := 12994) (n := 2) c11602 Psi2.Verified.b11602
  let c11802 : chunk 11800 12994 2 (0,0) = some (11746592619699,1468) :=
    chunk_append (a := 11700) (b := 100) (f := 12994) (n := 2) c11702 Psi2.Verified.b11702
  let c11902 : chunk 11900 12994 2 (0,0) = some (11854459363343,1480) :=
    chunk_append (a := 11800) (b := 100) (f := 12994) (n := 2) c11802 Psi2.Verified.b11802
  let c12001 : chunk 11999 12994 2 (0,0) = some (11976505054794,1493) :=
    chunk_append (a := 11900) (b := 99) (f := 12994) (n := 2) c11902 Psi2.Verified.b11902
  c12001

theorem actual_source_projection (n : Nat) (_hn : 2 ≤ n) (hN : n ≤ 12000) :
    ∃ words, SourceProjection n words :=
  Exists.elim (chunk_take (k := n-1) (Nat.sub_le_sub_right hN 1) all_source_cells)
    (fun words run => ⟨words, 12994, run⟩)

end RHFrontier.D30.State

#print axioms RHFrontier.D30.State.projection_values
#print axioms RHFrontier.D30.State.projection_source_trace
#print axioms RHFrontier.D30.State.all_source_cells
#print axioms RHFrontier.D30.State.actual_source_projection

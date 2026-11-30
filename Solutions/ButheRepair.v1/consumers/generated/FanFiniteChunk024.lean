/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteRecords
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ButheRepair.FanPomerance.Finite.Data
open ButheRepair.FanPomerance.Finite
theorem words024 : ((records.drop 768).take 32).all (rowOK) = true := by
  change ([⟨5851,8674367734,115282178,115282165,19703,1521512114⟩,
    ⟨5857,8675392674,115268558,115268545,19681,1521531795⟩,
    ⟨5861,8676075384,115259488,115259475,19666,1521551461⟩,
    ⟨5867,8677098576,115245896,115245884,19644,1521571105⟩,
    ⟨5869,8677439408,115241370,115241357,19636,1521590741⟩,
    ⟨5879,8679141826,115218765,115218752,19599,1521610340⟩,
    ⟨5881,8679481962,115214250,115214237,19591,1521629931⟩,
    ⟨5897,8682198894,115178196,115178183,19532,1521649463⟩,
    ⟨5903,8683215842,115164707,115164694,19510,1521668973⟩,
    ⟨5923,8686598222,115119864,115119851,19437,1521688410⟩,
    ⟨5927,8687273328,115110918,115110905,19422,1521707832⟩,
    ⟨5939,8689295914,115084124,115084111,19378,1521727210⟩,
    ⟨5953,8691650438,115052948,115052935,19327,1521746537⟩,
    ⟨5981,8696342922,114990866,114990853,19227,1521765764⟩,
    ⟨5987,8697345596,114977609,114977597,19205,1521784969⟩,
    ⟨6007,8700680602,114933538,114933525,19134,1521804103⟩,
    ⟨6011,8701346270,114924745,114924733,19120,1521823223⟩,
    ⟨6029,8704336308,114885267,114885255,19056,1521842279⟩,
    ⟨6037,8705662346,114867768,114867755,19028,1521861307⟩,
    ⟨6043,8706655724,114854662,114854650,19007,1521880314⟩,
    ⟨6047,8707317428,114845934,114845921,18993,1521899307⟩,
    ⟨6053,8708309164,114832855,114832842,18972,1521918279⟩,
    ⟨6067,8710619396,114802399,114802386,18923,1521937202⟩,
    ⟨6073,8711607864,114789373,114789360,18902,1521956104⟩,
    ⟨6079,8712595356,114776363,114776350,18881,1521974985⟩,
    ⟨6089,8714239012,114754714,114754701,18847,1521993832⟩,
    ⟨6091,8714567418,114750389,114750377,18840,1522012672⟩,
    ⟨6101,8716207838,114728793,114728780,18805,1522031477⟩,
    ⟨6113,8718172794,114702935,114702922,18764,1522050241⟩,
    ⟨6121,8719480626,114685730,114685718,18737,1522068978⟩,
    ⟨6131,8721113014,114664264,114664251,18703,1522087681⟩,
    ⟨6133,8721439172,114659976,114659963,18696,1522106377⟩] : List PrimeWord).all rowOK = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, ⟨by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel, by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms words024
theorem prefixes024 : ((records.drop 768).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes024
theorem pairs024 : ((records.drop 768).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs024
end ButheRepair.FanPomerance.Finite.Data

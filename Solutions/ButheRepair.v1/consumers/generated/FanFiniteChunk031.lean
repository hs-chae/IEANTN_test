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
theorem words031 : ((records.drop 992).take 32).all (rowOK) = true := by
  change ([⟨7867,8970431938,111477353,111477341,14171,1525242965⟩,
    ⟨7873,8971194326,111467879,111467867,14159,1525257124⟩,
    ⟨7877,8971702266,111461568,111461556,14151,1525271275⟩,
    ⟨7879,8971956134,111458414,111458402,14147,1525285422⟩,
    ⟨7883,8972463688,111452109,111452097,14139,1525299561⟩,
    ⟨7901,8974744476,111423786,111423773,14103,1525313664⟩,
    ⟨7907,8975503588,111414362,111414350,14091,1525327755⟩,
    ⟨7919,8977020078,111395541,111395528,14067,1525341822⟩,
    ⟨7927,8978029796,111383012,111383000,14052,1525355874⟩,
    ⟨7933,8978786418,111373626,111373614,14040,1525369914⟩,
    ⟨7937,8979290514,111367374,111367362,14032,1525383946⟩,
    ⟨7949,8980801278,111348640,111348627,14008,1525397954⟩,
    ⟨7951,8981052848,111345521,111345508,14004,1525411958⟩,
    ⟨7963,8982560956,111326826,111326814,13981,1525425939⟩,
    ⟨7993,8986321302,111280241,111280229,13923,1525439862⟩,
    ⟨8009,8988321054,111255483,111255471,13892,1525453754⟩,
    ⟨8011,8988570740,111252393,111252381,13888,1525467642⟩,
    ⟨8017,8989319426,111243127,111243115,13876,1525481518⟩,
    ⟨8039,8992059840,111209225,111209213,13834,1525495352⟩,
    ⟨8053,8993799836,111187710,111187698,13807,1525509159⟩,
    ⟨8059,8994544624,111178503,111178491,13796,1525522955⟩,
    ⟨8069,8995784698,111163177,111163165,13777,1525536732⟩,
    ⟨8081,8997270770,111144816,111144804,13754,1525550486⟩,
    ⟨8087,8998012978,111135648,111135636,13743,1525564229⟩,
    ⟨8089,8998260254,111132594,111132582,13739,1525577968⟩,
    ⟨8093,8998754632,111126489,111126477,13732,1525591700⟩,
    ⟨8101,8999742652,111114289,111114277,13717,1525605417⟩,
    ⟨8111,9000976310,111099060,111099048,13698,1525619115⟩,
    ⟨8117,9001715770,111089933,111089921,13687,1525632802⟩,
    ⟨8123,9002454686,111080815,111080803,13675,1525646477⟩,
    ⟨8147,9005404906,111044424,111044412,13631,1525660108⟩,
    ⟨8161,9007121854,111023257,111023245,13605,1525673713⟩] : List PrimeWord).all rowOK = true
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
#print axioms words031
theorem prefixes031 : ((records.drop 992).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes031
theorem pairs031 : ((records.drop 992).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs031
end ButheRepair.FanPomerance.Finite.Data

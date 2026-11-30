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
theorem words014 : ((records.drop 448).take 32).all (rowOK) = true := by
  change ([⟨3169,8061171238,124051453,124051438,39146,1512732887⟩,
    ⟨3181,8064950768,123993318,123993303,38980,1512771867⟩,
    ⟨3187,8066835192,123964353,123964338,38897,1512810764⟩,
    ⟨3191,8068089502,123945081,123945066,38843,1512849607⟩,
    ⟨3203,8071843026,123887444,123887430,38679,1512888286⟩,
    ⟨3209,8073714518,123858727,123858712,38598,1512926884⟩,
    ⟨3217,8076204404,123820542,123820527,38490,1512965374⟩,
    ⟨3221,8077447028,123801493,123801479,38436,1513003810⟩,
    ⟨3229,8079927648,123763485,123763470,38329,1513042139⟩,
    ⟨3251,8086717796,123659565,123659550,38038,1513080177⟩,
    ⟨3253,8087332804,123650161,123650146,38012,1513118189⟩,
    ⟨3257,8088561682,123631375,123631360,37959,1513156148⟩,
    ⟨3259,8089175556,123621993,123621978,37933,1513194081⟩,
    ⟨3271,8092850904,123565850,123565836,37777,1513231858⟩,
    ⟨3299,8101374546,123435844,123435829,37417,1513269275⟩,
    ⟨3301,8101980608,123426610,123426596,37391,1513306666⟩,
    ⟨3307,8103796590,123398952,123398937,37315,1513343981⟩,
    ⟨3313,8105609278,123371356,123371341,37239,1513381220⟩,
    ⟨3319,8107418686,123343822,123343807,37163,1513418383⟩,
    ⟨3323,8108623144,123325500,123325485,37113,1513455496⟩,
    ⟨3329,8110427114,123298069,123298055,37038,1513492534⟩,
    ⟨3331,8111027714,123288939,123288925,37013,1513529547⟩,
    ⟨3343,8114623762,123234303,123234288,36864,1513566411⟩,
    ⟨3347,8115819580,123216145,123216131,36814,1513603225⟩,
    ⟨3359,8119398466,123161834,123161819,36667,1513639892⟩,
    ⟨3361,8119993704,123152805,123152791,36642,1513676534⟩,
    ⟨3371,8122964590,123107764,123107749,36520,1513713054⟩,
    ⟨3373,8123557708,123098775,123098761,36496,1513749550⟩,
    ⟨3389,8128290048,123027106,123027092,36302,1513785852⟩,
    ⟨3391,8128880016,123018177,123018163,36278,1513822130⟩,
    ⟨3407,8133587294,122946981,122946967,36087,1513858217⟩,
    ⟨3413,8135346826,122920390,122920375,36016,1513894233⟩] : List PrimeWord).all rowOK = true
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
#print axioms words014
theorem prefixes014 : ((records.drop 448).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes014
theorem pairs014 : ((records.drop 448).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs014
end ButheRepair.FanPomerance.Finite.Data

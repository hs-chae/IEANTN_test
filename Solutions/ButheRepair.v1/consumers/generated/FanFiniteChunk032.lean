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
theorem words032 : ((records.drop 1024).take 32).all (rowOK) = true := by
  change ([⟨8167,9007856788,111014199,111014187,13594,1525687307⟩,
    ⟨8171,9008346444,111008165,111008153,13586,1525700893⟩,
    ⟨8179,9009325036,110996107,110996095,13571,1525714464⟩,
    ⟨8191,9010791134,110978047,110978035,13549,1525728013⟩,
    ⟨8209,9012986254,110951018,110951006,13516,1525741529⟩,
    ⟨8219,9014203686,110936034,110936022,13498,1525755027⟩,
    ⟨8221,9014446996,110933039,110933027,13494,1525768521⟩,
    ⟨8231,9015662654,110918081,110918069,13476,1525781997⟩,
    ⟨8233,9015905608,110915093,110915080,13473,1525795470⟩,
    ⟨8237,9016391338,110909117,110909105,13465,1525808935⟩,
    ⟨8243,9017119494,110900161,110900149,13454,1525822389⟩,
    ⟨8263,9019542856,110870365,110870353,13418,1525835807⟩,
    ⟨8269,9020268724,110861443,110861431,13407,1525849214⟩,
    ⟨8273,9020752340,110855499,110855487,13400,1525862614⟩,
    ⟨8287,9022443160,110834725,110834713,13375,1525875989⟩,
    ⟨8291,9022925730,110828797,110828785,13368,1525889357⟩,
    ⟨8293,9023166924,110825835,110825823,13364,1525902721⟩,
    ⟨8297,9023649144,110819912,110819900,13357,1525916078⟩,
    ⟨8311,9025335078,110799211,110799199,13332,1525929410⟩,
    ⟨8317,9026056752,110790352,110790340,13321,1525942731⟩,
    ⟨8329,9027498542,110772658,110772646,13300,1525956031⟩,
    ⟨8353,9030375896,110737362,110737350,13258,1525969289⟩,
    ⟨8363,9031572354,110722692,110722680,13240,1525982529⟩,
    ⟨8369,9032289542,110713900,110713888,13230,1525995759⟩,
    ⟨8377,9033244994,110702190,110702178,13216,1526008975⟩,
    ⟨8387,9034438028,110687571,110687559,13198,1526022173⟩,
    ⟨8389,9034676464,110684650,110684638,13195,1526035368⟩,
    ⟨8419,9038246196,110640934,110640922,13142,1526048510⟩,
    ⟨8423,9038721198,110635120,110635108,13135,1526061645⟩,
    ⟨8429,9039433280,110626405,110626393,13125,1526074770⟩,
    ⟨8431,9039670528,110623501,110623489,13122,1526087892⟩,
    ⟨8443,9041092836,110606098,110606087,13101,1526100993⟩] : List PrimeWord).all rowOK = true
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
#print axioms words032
theorem prefixes032 : ((records.drop 1024).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes032
theorem pairs032 : ((records.drop 1024).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs032
end ButheRepair.FanPomerance.Finite.Data

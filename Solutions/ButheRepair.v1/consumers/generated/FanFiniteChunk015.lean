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
theorem words015 : ((records.drop 480).take 32).all (rowOK) = true := by
  change ([⟨3433,8141189668,122832171,122832157,35780,1513930013⟩,
    ⟨3449,8145839486,122762056,122762042,35594,1513965607⟩,
    ⟨3457,8148156316,122727150,122727136,35502,1514001109⟩,
    ⟨3461,8149312720,122709735,122709720,35455,1514036564⟩,
    ⟨3463,8149890420,122701037,122701022,35433,1514071997⟩,
    ⟨3467,8151044822,122683659,122683645,35387,1514107384⟩,
    ⟨3469,8151621524,122674980,122674965,35364,1514142748⟩,
    ⟨3491,8157943384,122579915,122579900,35114,1514177862⟩,
    ⟨3499,8160232370,122545530,122545516,35024,1514212886⟩,
    ⟨3511,8163656052,122494137,122494123,34889,1514247775⟩,
    ⟨3517,8165363510,122468522,122468508,34822,1514282597⟩,
    ⟨3527,8168202804,122425952,122425938,34712,1514317309⟩,
    ⟨3529,8168769698,122417456,122417441,34689,1514351998⟩,
    ⟨3533,8169902524,122400482,122400467,34645,1514386643⟩,
    ⟨3539,8171599354,122375065,122375051,34579,1514421222⟩,
    ⟨3541,8172164328,122366605,122366591,34558,1514455780⟩,
    ⟨3547,8173857330,122341260,122341246,34492,1514490272⟩,
    ⟨3557,8176672648,122299136,122299122,34383,1514524655⟩,
    ⟨3559,8177234760,122290729,122290715,34361,1514559016⟩,
    ⟨3571,8180600824,122240411,122240396,34232,1514593248⟩,
    ⟨3581,8183397246,122198639,122198624,34125,1514627373⟩,
    ⟨3583,8183955594,122190302,122190287,34103,1514661476⟩,
    ⟨3593,8186742664,122148704,122148689,33997,1514695473⟩,
    ⟨3607,8190631560,122090708,122090693,33849,1514729322⟩,
    ⟨3613,8192293606,122065938,122065924,33786,1514763108⟩,
    ⟨3617,8193400108,122049453,122049439,33744,1514796852⟩,
    ⟨3623,8195057566,122024769,122024754,33681,1514830533⟩,
    ⟨3631,8197263246,121991935,121991921,33598,1514864131⟩,
    ⟨3637,8198914318,121967369,121967354,33536,1514897667⟩,
    ⟨3643,8200562674,121942852,121942838,33474,1514931141⟩,
    ⟨3659,8204945040,121877721,121877707,33310,1514964451⟩,
    ⟨3671,8208219258,121829105,121829090,33187,1514997638⟩] : List PrimeWord).all rowOK = true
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
#print axioms words015
theorem prefixes015 : ((records.drop 480).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes015
theorem pairs015 : ((records.drop 480).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs015
end ButheRepair.FanPomerance.Finite.Data

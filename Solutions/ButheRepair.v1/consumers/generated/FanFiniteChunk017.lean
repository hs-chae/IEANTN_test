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
theorem words017 : ((records.drop 544).take 32).all (rowOK) = true := by
  change ([⟨3929,8276140094,120829275,120829261,30754,1516050086⟩,
    ⟨3931,8276648998,120821845,120821831,30736,1516080822⟩,
    ⟨3943,8279697012,120777367,120777353,30631,1516111453⟩,
    ⟨3947,8280710948,120762578,120762564,30597,1516142050⟩,
    ⟨3967,8285765294,120688913,120688899,30424,1516172474⟩,
    ⟨3989,8291295726,120608411,120608397,30236,1516202710⟩,
    ⟨4001,8294299484,120564733,120564719,30134,1516232844⟩,
    ⟨4003,8294799236,120557469,120557455,30117,1516262961⟩,
    ⟨4007,8295797984,120542955,120542941,30084,1516293045⟩,
    ⟨4013,8297294246,120521217,120521203,30033,1516323078⟩,
    ⟨4019,8298788266,120499520,120499506,29983,1516353061⟩,
    ⟨4021,8299285782,120492297,120492283,29966,1516383027⟩,
    ⟨4027,8300776834,120470653,120470639,29916,1516412943⟩,
    ⟨4049,8306225090,120391633,120391619,29734,1516442677⟩,
    ⟨4051,8306718918,120384476,120384462,29718,1516472395⟩,
    ⟨4057,8308198938,120363031,120363017,29668,1516502063⟩,
    ⟨4073,8312134984,120306035,120306021,29538,1516531601⟩,
    ⟨4079,8313607016,120284733,120284720,29489,1516561090⟩,
    ⟨4091,8316544592,120242246,120242232,29392,1516590482⟩,
    ⟨4093,8317033350,120235180,120235166,29376,1516619858⟩,
    ⟨4099,8318498192,120214008,120213994,29328,1516649186⟩,
    ⟨4111,8321421460,120171777,120171763,29232,1516678418⟩,
    ⟨4127,8325305900,120115707,120115693,29105,1516707523⟩,
    ⟨4129,8325790398,120108717,120108703,29090,1516736613⟩,
    ⟨4133,8326758686,120094750,120094736,29058,1516765671⟩,
    ⟨4139,8328209364,120073831,120073817,29011,1516794682⟩,
    ⟨4153,8331586114,120025166,120025152,28901,1516823583⟩,
    ⟨4157,8332548810,120011299,120011285,28870,1516852453⟩,
    ⟨4159,8333029812,120004371,120004357,28855,1516881308⟩,
    ⟨4177,8337348436,119942211,119942197,28715,1516910023⟩,
    ⟨4201,8343077742,119859845,119859831,28532,1516938555⟩,
    ⟨4211,8345455300,119825698,119825684,28456,1516967011⟩] : List PrimeWord).all rowOK = true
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
#print axioms words017
theorem prefixes017 : ((records.drop 544).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes017
theorem pairs017 : ((records.drop 544).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs017
end ButheRepair.FanPomerance.Finite.Data

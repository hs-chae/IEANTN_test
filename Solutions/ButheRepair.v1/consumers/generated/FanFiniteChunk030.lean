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
theorem words030 : ((records.drop 960).take 32).all (rowOK) = true := by
  change ([⟨7573,8932344432,111952692,111952680,14784,1524779103⟩,
    ⟨7577,8932872486,111946074,111946062,14775,1524793878⟩,
    ⟨7583,8933664042,111936155,111936143,14762,1524808640⟩,
    ⟨7589,8934454972,111926246,111926234,14749,1524823389⟩,
    ⟨7591,8934718476,111922945,111922933,14745,1524838134⟩,
    ⟨7603,8936298048,111903162,111903149,14719,1524852853⟩,
    ⟨7607,8936824020,111896576,111896563,14710,1524867563⟩,
    ⟨7621,8938662738,111873558,111873546,14680,1524882243⟩,
    ⟨7639,8941021850,111844040,111844028,14642,1524896885⟩,
    ⟨7643,8941545342,111837492,111837480,14633,1524911518⟩,
    ⟨7649,8942330066,111827678,111827665,14620,1524926138⟩,
    ⟨7669,8944941372,111795032,111795020,14578,1524940716⟩,
    ⟨7673,8945462820,111788515,111788503,14570,1524955286⟩,
    ⟨7681,8946504892,111775494,111775482,14553,1524969839⟩,
    ⟨7687,8947285734,111765739,111765727,14540,1524984379⟩,
    ⟨7691,8947805958,111759241,111759229,14532,1524998911⟩,
    ⟨7699,8948845596,111746258,111746245,14515,1525013426⟩,
    ⟨7703,8949365006,111739772,111739760,14507,1525027933⟩,
    ⟨7717,8951180832,111717105,111717092,14477,1525042410⟩,
    ⟨7723,8951958032,111707405,111707393,14465,1525056875⟩,
    ⟨7727,8952475834,111700944,111700932,14456,1525071331⟩,
    ⟨7741,8954286024,111678363,111678351,14427,1525085758⟩,
    ⟨7753,8955835006,111659047,111659035,14403,1525100161⟩,
    ⟨7757,8956350804,111652617,111652605,14394,1525114555⟩,
    ⟨7759,8956608604,111649403,111649391,14390,1525128945⟩,
    ⟨7789,8960467628,111601319,111601307,14329,1525143274⟩,
    ⟨7793,8960981038,111594925,111594913,14320,1525157594⟩,
    ⟨7817,8964055992,111556644,111556632,14272,1525171866⟩,
    ⟨7823,8964823252,111547097,111547084,14259,1525186125⟩,
    ⟨7829,8965589934,111537558,111537546,14247,1525200372⟩,
    ⟨7841,8967121520,111518507,111518495,14223,1525214595⟩,
    ⟨7853,8968650764,111499492,111499480,14199,1525228794⟩] : List PrimeWord).all rowOK = true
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
#print axioms words030
theorem prefixes030 : ((records.drop 960).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes030
theorem pairs030 : ((records.drop 960).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs030
end ButheRepair.FanPomerance.Finite.Data

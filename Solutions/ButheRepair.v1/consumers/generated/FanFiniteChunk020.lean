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
theorem words020 : ((records.drop 640).take 32).all (rowOK) = true := by
  change ([⟨4759,8467792710,118094530,118094517,24815,1518695082⟩,
    ⟨4783,8472823114,118024417,118024403,24676,1518719758⟩,
    ⟨4787,8473659058,118012773,118012760,24653,1518744411⟩,
    ⟨4789,8474076770,118006956,118006942,24642,1518769053⟩,
    ⟨4793,8474911666,117995331,117995317,24619,1518793672⟩,
    ⟨4799,8476162710,117977915,117977902,24584,1518818256⟩,
    ⟨4801,8476579376,117972116,117972102,24573,1518842829⟩,
    ⟨4813,8479075740,117937383,117937370,24504,1518867333⟩,
    ⟨4817,8479906476,117925829,117925816,24482,1518891815⟩,
    ⟨4831,8482808632,117885484,117885471,24402,1518916217⟩,
    ⟨4861,8488999324,117799515,117799502,24234,1518940451⟩,
    ⟨4871,8491054404,117771004,117770991,24178,1518964629⟩,
    ⟨4877,8492285426,117753932,117753919,24145,1518988774⟩,
    ⟨4889,8494742932,117719867,117719853,24079,1519012853⟩,
    ⟨4903,8497602410,117680253,117680240,24002,1519036855⟩,
    ⟨4909,8498825402,117663319,117663306,23969,1519060824⟩,
    ⟨4919,8500860406,117635152,117635138,23915,1519084739⟩,
    ⟨4931,8503296956,117601444,117601431,23850,1519108589⟩,
    ⟨4933,8503702470,117595836,117595823,23839,1519132428⟩,
    ⟨4937,8504513008,117584629,117584615,23818,1519156246⟩,
    ⟨4943,8505727582,117567838,117567825,23785,1519180031⟩,
    ⟨4951,8507344724,117545490,117545477,23742,1519203773⟩,
    ⟨4957,8508555868,117528758,117528745,23710,1519227483⟩,
    ⟨4967,8510571184,117500927,117500914,23657,1519251140⟩,
    ⟨4969,8510973758,117495369,117495356,23646,1519274786⟩,
    ⟨4973,8511778428,117484262,117484248,23625,1519298411⟩,
    ⟨4987,8514589674,117445472,117445459,23551,1519321962⟩,
    ⟨4993,8515792082,117428889,117428876,23519,1519345481⟩,
    ⟨4999,8516993040,117412331,117412317,23488,1519368969⟩,
    ⟨5003,8517792880,117401306,117401292,23467,1519392436⟩,
    ⟨5009,8518991442,117384788,117384775,23435,1519415871⟩,
    ⟨5011,8519390644,117379288,117379274,23425,1519439296⟩] : List PrimeWord).all rowOK = true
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
#print axioms words020
theorem prefixes020 : ((records.drop 640).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes020
theorem pairs020 : ((records.drop 640).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs020
end ButheRepair.FanPomerance.Finite.Data

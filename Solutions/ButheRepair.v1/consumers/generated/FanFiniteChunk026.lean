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
theorem words026 : ((records.drop 832).take 32).all (rowOK) = true := by
  change ([⟨6389,8762332906,114124859,114124846,17863,1522707757⟩,
    ⟨6397,8763584276,114108563,114108550,17838,1522725595⟩,
    ⟨6421,8767329016,114059824,114059811,17764,1522743359⟩,
    ⟨6427,8768263012,114047674,114047662,17746,1522761105⟩,
    ⟨6449,8771680226,114003244,114003232,17678,1522778783⟩,
    ⟨6451,8771990306,113999214,113999202,17672,1522796455⟩,
    ⟨6469,8774776682,113963015,113963002,17617,1522814072⟩,
    ⟨6473,8775394824,113954987,113954975,17605,1522831677⟩,
    ⟨6481,8776629966,113938950,113938938,17581,1522849258⟩,
    ⟨6491,8778171748,113918938,113918926,17551,1522866809⟩,
    ⟨6521,8782782886,113859128,113859116,17461,1522884270⟩,
    ⟨6529,8784008940,113843236,113843224,17437,1522901707⟩,
    ⟨6547,8786762074,113807566,113807553,17384,1522919091⟩,
    ⟨6551,8787372854,113799656,113799643,17372,1522936463⟩,
    ⟨6553,8787678104,113795703,113795690,17366,1522953829⟩,
    ⟨6563,8789202960,113775960,113775947,17336,1522971165⟩,
    ⟨6569,8790116760,113764132,113764120,17319,1522988484⟩,
    ⟨6571,8790421174,113760192,113760180,17313,1523005797⟩,
    ⟨6577,8791333860,113748382,113748370,17295,1523023092⟩,
    ⟨6581,8791941850,113740516,113740504,17284,1523040376⟩,
    ⟨6599,8794673268,113705191,113705178,17231,1523057607⟩,
    ⟨6607,8795884838,113689529,113689516,17208,1523074815⟩,
    ⟨6619,8797699448,113666079,113666067,17173,1523091988⟩,
    ⟨6637,8800415198,113631003,113630990,17121,1523109109⟩,
    ⟨6653,8802823026,113599921,113599909,17075,1523126184⟩,
    ⟨6659,8803724466,113588290,113588277,17058,1523143242⟩,
    ⟨6661,8804024766,113584415,113584403,17053,1523160295⟩,
    ⟨6673,8805824678,113561199,113561186,17019,1523177314⟩,
    ⟨6679,8806723420,113549609,113549597,17001,1523194315⟩,
    ⟨6689,8808219534,113530323,113530310,16973,1523211288⟩,
    ⟨6691,8808518484,113526469,113526457,16968,1523228256⟩,
    ⟨6701,8810011912,113507225,113507212,16939,1523245195⟩] : List PrimeWord).all rowOK = true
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
#print axioms words026
theorem prefixes026 : ((records.drop 832).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes026
theorem pairs026 : ((records.drop 832).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs026
end ButheRepair.FanPomerance.Finite.Data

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
theorem words021 : ((records.drop 672).take 32).all (rowOK) = true := by
  change ([⟨5021,8521384266,117351826,117351813,23373,1519462669⟩,
    ⟨5023,8521782514,117346342,117346329,23362,1519486031⟩,
    ⟨5039,8524962796,117302565,117302552,23279,1519509310⟩,
    ⟨5051,8527341394,117269845,117269832,23218,1519532528⟩,
    ⟨5059,8528923984,117248085,117248072,23177,1519555705⟩,
    ⟨5077,8532475684,117199280,117199266,23085,1519578790⟩,
    ⟨5081,8533263242,117188463,117188450,23065,1519601855⟩,
    ⟨5087,8534443414,117172258,117172245,23034,1519624889⟩,
    ⟨5099,8536799590,117139918,117139905,22974,1519647863⟩,
    ⟨5101,8537191746,117134537,117134524,22964,1519670827⟩,
    ⟨5107,8538367294,117118410,117118397,22933,1519693760⟩,
    ⟨5113,8539541464,117102307,117102293,22903,1519716663⟩,
    ⟨5119,8540714256,117086227,117086213,22873,1519739536⟩,
    ⟨5147,8546169168,117011492,117011479,22734,1519762270⟩,
    ⟨5153,8547334218,116995543,116995529,22705,1519784975⟩,
    ⟨5167,8550047396,116958416,116958403,22636,1519807611⟩,
    ⟨5171,8550821242,116947832,116947819,22617,1519830228⟩,
    ⟨5179,8552367136,116926693,116926679,22578,1519852806⟩,
    ⟨5189,8554296146,116900326,116900312,22529,1519875335⟩,
    ⟨5197,8555836682,116879277,116879264,22490,1519897825⟩,
    ⟨5209,8558143046,116847779,116847765,22432,1519920257⟩,
    ⟨5227,8561592648,116800699,116800686,22346,1519942603⟩,
    ⟨5231,8562357614,116790264,116790251,22327,1519964930⟩,
    ⟨5233,8562739874,116785050,116785037,22318,1519987248⟩,
    ⟨5237,8563503962,116774630,116774617,22299,1520009547⟩,
    ⟨5261,8568076268,116712314,116712300,22185,1520031732⟩,
    ⟨5273,8570354606,116681287,116681274,22129,1520053861⟩,
    ⟨5279,8571491830,116665806,116665793,22100,1520075961⟩,
    ⟨5281,8571870620,116660651,116660638,22091,1520098052⟩,
    ⟨5297,8574895770,116619494,116619481,22017,1520120069⟩,
    ⟨5303,8576027846,116604100,116604086,21989,1520142058⟩,
    ⟨5309,8577158642,116588727,116588713,21961,1520164019⟩] : List PrimeWord).all rowOK = true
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
#print axioms words021
theorem prefixes021 : ((records.drop 672).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes021
theorem pairs021 : ((records.drop 672).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs021
end ButheRepair.FanPomerance.Finite.Data

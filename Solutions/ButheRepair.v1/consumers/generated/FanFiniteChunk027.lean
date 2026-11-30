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
theorem words027 : ((records.drop 864).take 32).all (rowOK) = true := by
  change ([⟨6703,8810310330,113503380,113503368,16934,1523262129⟩,
    ⟨6709,8811205054,113491855,113491842,16917,1523279046⟩,
    ⟨6719,8812694478,113472674,113472661,16889,1523295935⟩,
    ⟨6733,8814775954,113445879,113445866,16850,1523312785⟩,
    ⟨6737,8815369868,113438236,113438223,16839,1523329624⟩,
    ⟨6761,8818925954,113392494,113392481,16772,1523346396⟩,
    ⟨6763,8819221722,113388691,113388678,16767,1523363163⟩,
    ⟨6779,8821584742,113358318,113358305,16722,1523379885⟩,
    ⟨6781,8821879726,113354527,113354515,16717,1523396602⟩,
    ⟨6791,8823353350,113335595,113335583,16690,1523413292⟩,
    ⟨6793,8823647816,113331813,113331801,16684,1523429976⟩,
    ⟨6803,8825118840,113312922,113312910,16657,1523446633⟩,
    ⟨6823,8828054402,113275243,113275230,16602,1523463235⟩,
    ⟨6827,8828640482,113267723,113267710,16592,1523479827⟩,
    ⟨6829,8828933396,113263965,113263953,16586,1523496413⟩,
    ⟨6833,8829518962,113256454,113256441,16575,1523512988⟩,
    ⟨6841,8830689068,113241447,113241434,16554,1523529542⟩,
    ⟨6857,8833025172,113211497,113211485,16511,1523546053⟩,
    ⟨6863,8833899808,113200288,113200276,16495,1523562548⟩,
    ⟨6869,8834773680,113189091,113189079,16479,1523579027⟩,
    ⟨6871,8835064800,113185362,113185349,16473,1523595500⟩,
    ⟨6883,8836809748,113163012,113162999,16441,1523611941⟩,
    ⟨6899,8839131618,113133286,113133273,16399,1523628340⟩,
    ⟨6907,8840290536,113118455,113118442,16378,1523644718⟩,
    ⟨6911,8840869490,113111047,113111035,16367,1523661085⟩,
    ⟨6917,8841737294,113099945,113099933,16352,1523677437⟩,
    ⟨6947,8846065058,113044613,113044601,16273,1523693710⟩,
    ⟨6949,8846352910,113040935,113040923,16268,1523709978⟩,
    ⟨6959,8847790930,113022563,113022550,16242,1523726220⟩,
    ⟨6961,8848078286,113018892,113018880,16237,1523742457⟩,
    ⟨6967,8848939860,113007888,113007876,16221,1523758678⟩,
    ⟨6971,8849513828,113000558,113000546,16211,1523774889⟩] : List PrimeWord).all rowOK = true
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
#print axioms words027
theorem prefixes027 : ((records.drop 864).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes027
theorem pairs027 : ((records.drop 864).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs027
end ButheRepair.FanPomerance.Finite.Data

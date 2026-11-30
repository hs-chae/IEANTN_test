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
theorem words034 : ((records.drop 1088).take 32).all (rowOK) = true := by
  change ([⟨8737,9075322018,110188928,110188916,12612,1526524079⟩,
    ⟨8741,9075779740,110183371,110183359,12606,1526536685⟩,
    ⟨8747,9076465924,110175041,110175029,12596,1526549281⟩,
    ⟨8753,9077151638,110166718,110166706,12587,1526561868⟩,
    ⟨8761,9078065194,110155632,110155620,12574,1526574442⟩,
    ⟨8779,9080117644,110130732,110130720,12545,1526586987⟩,
    ⟨8783,9080573174,110125207,110125196,12539,1526599526⟩,
    ⟨8803,9082847712,110097630,110097618,12507,1526612033⟩,
    ⟨8807,9083301998,110092123,110092112,12501,1526624534⟩,
    ⟨8819,9084663624,110075623,110075611,12482,1526637016⟩,
    ⟨8821,9084890380,110072875,110072863,12479,1526649495⟩,
    ⟨8831,9086023396,110059149,110059137,12463,1526661958⟩,
    ⟨8837,9086702592,110050923,110050911,12454,1526674412⟩,
    ⟨8839,9086928886,110048182,110048170,12451,1526686863⟩,
    ⟨8849,9088059598,110034490,110034478,12435,1526699298⟩,
    ⟨8861,9089414762,110018085,110018073,12416,1526711714⟩,
    ⟨8863,9089640446,110015353,110015341,12413,1526724127⟩,
    ⟨8867,9090091660,110009892,110009880,12407,1526736534⟩,
    ⟨8887,9092344674,109982633,109982621,12376,1526748910⟩,
    ⟨8893,9093019590,109974469,109974458,12367,1526761277⟩,
    ⟨8923,9096387352,109933753,109933742,12321,1526773598⟩,
    ⟨8929,9097059546,109925630,109925618,12312,1526785910⟩,
    ⟨8933,9097507422,109920219,109920207,12305,1526798215⟩,
    ⟨8941,9098402576,109909404,109909392,12293,1526810508⟩,
    ⟨8951,9099520398,109895902,109895890,12278,1526822786⟩,
    ⟨8963,9100860132,109879725,109879713,12260,1526835046⟩,
    ⟨8969,9101529326,109871646,109871634,12251,1526847297⟩,
    ⟨8971,9101752292,109868954,109868942,12248,1526859545⟩,
    ⟨8999,9104868598,109831349,109831338,12205,1526871750⟩,
    ⟨9001,9105090822,109828669,109828657,12202,1526883952⟩,
    ⟨9007,9105757190,109820631,109820620,12193,1526896145⟩,
    ⟨9011,9106201192,109815277,109815265,12187,1526908332⟩] : List PrimeWord).all rowOK = true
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
#print axioms words034
theorem prefixes034 : ((records.drop 1088).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes034
theorem pairs034 : ((records.drop 1088).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs034
end ButheRepair.FanPomerance.Finite.Data

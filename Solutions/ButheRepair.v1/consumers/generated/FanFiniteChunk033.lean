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
theorem words033 : ((records.drop 1056).take 32).all (rowOK) = true := by
  change ([⟨8447,9041566488,110600304,110600292,13094,1526114087⟩,
    ⟨8461,9043222508,110580051,110580039,13070,1526127157⟩,
    ⟨8467,9043931394,110571383,110571371,13060,1526140217⟩,
    ⟨8501,9047938944,110522409,110522397,13002,1526153219⟩,
    ⟨8513,9049349546,110505180,110505169,12981,1526166200⟩,
    ⟨8521,9050288842,110493712,110493700,12968,1526179168⟩,
    ⟨8527,9050992738,110485118,110485106,12958,1526192126⟩,
    ⟨8537,9052164796,110470813,110470801,12941,1526205067⟩,
    ⟨8539,9052399042,110467954,110467942,12937,1526218004⟩,
    ⟨8543,9052867372,110462240,110462228,12931,1526230935⟩,
    ⟨8563,9055205734,110433714,110433703,12897,1526243832⟩,
    ⟨8573,9056372870,110419482,110419470,12880,1526256712⟩,
    ⟨8581,9057305596,110408111,110408099,12867,1526269579⟩,
    ⟨8597,9059168444,110385408,110385396,12840,1526282419⟩,
    ⟨8599,9059401056,110382574,110382562,12837,1526295256⟩,
    ⟨8609,9060563306,110368414,110368402,12821,1526308077⟩,
    ⟨8623,9062188192,110348625,110348613,12798,1526320875⟩,
    ⟨8627,9062651958,110342978,110342966,12791,1526333666⟩,
    ⟨8629,9062883762,110340156,110340144,12788,1526346454⟩,
    ⟨8641,9064273456,110323239,110323227,12768,1526359222⟩,
    ⟨8647,9064967578,110314791,110314779,12758,1526371980⟩,
    ⟨8663,9066816222,110292299,110292287,12732,1526384712⟩,
    ⟨8669,9067508584,110283877,110283865,12722,1526397434⟩,
    ⟨8677,9068430986,110272660,110272648,12709,1526410143⟩,
    ⟨8681,9068891868,110267056,110267044,12703,1526422846⟩,
    ⟨8689,9069812996,110255857,110255845,12690,1526435536⟩,
    ⟨8693,9070273242,110250262,110250250,12683,1526448219⟩,
    ⟨8699,9070963214,110241876,110241864,12673,1526460892⟩,
    ⟨8707,9071882440,110230706,110230694,12661,1526473553⟩,
    ⟨8713,9072571302,110222336,110222324,12651,1526486204⟩,
    ⟨8719,9073259690,110213974,110213962,12641,1526498845⟩,
    ⟨8731,9074635048,110197270,110197258,12622,1526511467⟩] : List PrimeWord).all rowOK = true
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
#print axioms words033
theorem prefixes033 : ((records.drop 1056).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes033
theorem pairs033 : ((records.drop 1056).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs033
end ButheRepair.FanPomerance.Finite.Data

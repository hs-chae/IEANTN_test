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
theorem words035 : ((records.drop 1120).take 32).all (rowOK) = true := by
  change ([⟨9013,9106423118,109812601,109812589,12184,1526920516⟩,
    ⟨9029,9108196758,109791217,109791205,12160,1526932676⟩,
    ⟨9041,9109524928,109775209,109775197,12142,1526944818⟩,
    ⟨9043,9109746116,109772544,109772532,12139,1526956957⟩,
    ⟨9049,9110409392,109764552,109764540,12131,1526969088⟩,
    ⟨9059,9111513878,109751246,109751235,12116,1526981204⟩,
    ⟨9067,9112396586,109740615,109740603,12104,1526993308⟩,
    ⟨9091,9115040052,109708789,109708777,12068,1527005376⟩,
    ⟨9103,9116359170,109692914,109692902,12051,1527017427⟩,
    ⟨9109,9117018074,109684987,109684975,12042,1527029469⟩,
    ⟨9127,9118992190,109661241,109661230,12016,1527041485⟩,
    ⟨9133,9119649366,109653339,109653327,12007,1527053492⟩,
    ⟨9137,9120087242,109648074,109648063,12001,1527065493⟩,
    ⟨9151,9121618300,109629670,109629658,11981,1527077474⟩,
    ⟨9157,9122273752,109621793,109621781,11972,1527089446⟩,
    ⟨9161,9122710480,109616545,109616533,11966,1527101412⟩,
    ⟨9173,9124019526,109600818,109600806,11949,1527113361⟩,
    ⟨9181,9124891270,109590347,109590336,11937,1527125298⟩,
    ⟨9187,9125544580,109582502,109582490,11928,1527137226⟩,
    ⟨9199,9126849922,109566829,109566817,11911,1527149137⟩,
    ⟨9203,9127284656,109561610,109561599,11905,1527161042⟩,
    ⟨9209,9127936404,109553787,109553776,11897,1527172939⟩,
    ⟨9221,9129238630,109538160,109538149,11880,1527184819⟩,
    ⟨9227,9129889108,109530356,109530344,11871,1527196690⟩,
    ⟨9239,9131188792,109514766,109514754,11854,1527208544⟩,
    ⟨9241,9131405242,109512170,109512158,11851,1527220395⟩,
    ⟨9257,9133135160,109491427,109491416,11828,1527232223⟩,
    ⟨9277,9135293356,109465560,109465548,11800,1527244023⟩,
    ⟨9281,9135724438,109460395,109460383,11795,1527255818⟩,
    ⟨9283,9135939908,109457813,109457802,11792,1527267610⟩,
    ⟨9293,9137016566,109444915,109444904,11778,1527279388⟩,
    ⟨9311,9138951634,109421742,109421730,11752,1527291140⟩] : List PrimeWord).all rowOK = true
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
#print axioms words035
theorem prefixes035 : ((records.drop 1120).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes035
theorem pairs035 : ((records.drop 1120).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs035
end ButheRepair.FanPomerance.Finite.Data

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
theorem words037 : ((records.drop 1184).take 32).all (rowOK) = true := by
  change ([⟨9601,9169622396,109055745,109055734,11359,1527672927⟩,
    ⟨9613,9170871486,109040892,109040880,11344,1527684271⟩,
    ⟨9619,9171495448,109033473,109033462,11336,1527695607⟩,
    ⟨9623,9171911204,109028531,109028519,11330,1527706937⟩,
    ⟨9629,9172534516,109021122,109021110,11323,1527718260⟩,
    ⟨9631,9172742200,109018654,109018642,11320,1527729580⟩,
    ⟨9643,9173987400,109003856,109003845,11304,1527740884⟩,
    ⟨9649,9174609420,108996466,108996454,11297,1527752181⟩,
    ⟨9661,9175852300,108981702,108981691,11281,1527763462⟩,
    ⟨9677,9177507072,108962052,108962041,11260,1527774722⟩,
    ⟨9679,9177713728,108959599,108959587,11258,1527785980⟩,
    ⟨9689,9178746358,108947340,108947329,11245,1527797225⟩,
    ⟨9697,9179571698,108937545,108937533,11235,1527808460⟩,
    ⟨9719,9181837870,108910658,108910646,11206,1527819666⟩,
    ⟨9721,9182043632,108908217,108908206,11204,1527830870⟩,
    ⟨9733,9183277310,108893587,108893575,11189,1527842059⟩,
    ⟨9739,9183893580,108886280,108886268,11181,1527853240⟩,
    ⟨9743,9184304216,108881411,108881400,11176,1527864416⟩,
    ⟨9749,9184919854,108874113,108874102,11168,1527875584⟩,
    ⟨9767,9186764494,108852252,108852240,11145,1527886729⟩,
    ⟨9769,9186969244,108849826,108849814,11143,1527897872⟩,
    ⟨9781,9188196868,108835283,108835271,11128,1527909000⟩,
    ⟨9787,9188810114,108828019,108828008,11120,1527920120⟩,
    ⟨9791,9189218734,108823180,108823168,11115,1527931235⟩,
    ⟨9803,9190443600,108808677,108808665,11100,1527942335⟩,
    ⟨9811,9191259344,108799019,108799008,11090,1527953425⟩,
    ⟨9817,9191870714,108791783,108791771,11082,1527964507⟩,
    ⟨9829,9193092340,108777326,108777315,11067,1527975574⟩,
    ⟨9833,9193499212,108772512,108772501,11062,1527986636⟩,
    ⟨9839,9194109216,108765295,108765284,11055,1527997691⟩,
    ⟨9851,9195328110,108750878,108750866,11040,1528008731⟩,
    ⟨9857,9195937002,108743677,108743666,11033,1528019764⟩] : List PrimeWord).all rowOK = true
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
#print axioms words037
theorem prefixes037 : ((records.drop 1184).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes037
theorem pairs037 : ((records.drop 1184).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs037
end ButheRepair.FanPomerance.Finite.Data

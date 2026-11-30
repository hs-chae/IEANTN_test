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
theorem words023 : ((records.drop 736).take 32).all (rowOK) = true := by
  change ([⟨5581,8627123118,115913496,115913483,20770,1520866749⟩,
    ⟨5591,8628913310,115889448,115889435,20728,1520887477⟩,
    ⟨5623,8634620476,115812850,115812837,20597,1520908074⟩,
    ⟨5639,8637461892,115774752,115774739,20532,1520928606⟩,
    ⟨5641,8637816502,115769999,115769986,20523,1520949129⟩,
    ⟨5647,8638879578,115755752,115755739,20499,1520969628⟩,
    ⟨5651,8639587668,115746265,115746252,20483,1520990111⟩,
    ⟨5653,8639941526,115741525,115741512,20475,1521010586⟩,
    ⟨5657,8640648862,115732050,115732037,20459,1521031045⟩,
    ⟨5659,8641002344,115727315,115727302,20451,1521051496⟩,
    ⟨5669,8642767884,115703675,115703662,20410,1521071906⟩,
    ⟨5683,8645234410,115670664,115670651,20354,1521092260⟩,
    ⟨5689,8646289630,115656547,115656534,20330,1521112590⟩,
    ⟨5693,8646992498,115647146,115647133,20314,1521132904⟩,
    ⟨5701,8648396744,115628368,115628355,20283,1521153187⟩,
    ⟨5711,8650149288,115604942,115604929,20243,1521173430⟩,
    ⟨5717,8651199340,115590910,115590897,20219,1521193649⟩,
    ⟨5737,8654691574,115544268,115544255,20141,1521213790⟩,
    ⟨5741,8655388558,115534964,115534951,20125,1521233915⟩,
    ⟨5743,8655736870,115530315,115530302,20117,1521254032⟩,
    ⟨5749,8656781072,115516379,115516366,20094,1521274126⟩,
    ⟨5779,8661985804,115446969,115446956,19977,1521294103⟩,
    ⟨5783,8662677722,115437748,115437735,19962,1521314065⟩,
    ⟨5791,8664060134,115419329,115419316,19931,1521333996⟩,
    ⟨5801,8665785462,115396349,115396336,19893,1521353889⟩,
    ⟨5807,8666819234,115382585,115382572,19870,1521373759⟩,
    ⟨5813,8667851936,115368838,115368825,19847,1521393606⟩,
    ⟨5821,8669227214,115350536,115350523,19817,1521413423⟩,
    ⟨5827,8670257434,115336830,115336817,19794,1521433217⟩,
    ⟨5839,8672314696,115309469,115309456,19749,1521452966⟩,
    ⟨5843,8672999508,115300364,115300352,19734,1521472700⟩,
    ⟨5849,8674025854,115286722,115286709,19711,1521492411⟩] : List PrimeWord).all rowOK = true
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
#print axioms words023
theorem prefixes023 : ((records.drop 736).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes023
theorem pairs023 : ((records.drop 736).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs023
end ButheRepair.FanPomerance.Finite.Data

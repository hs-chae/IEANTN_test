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
theorem words029 : ((records.drop 928).take 32).all (rowOK) = true := by
  change ([⟨7283,8893298008,112444225,112444213,15440,1524297174⟩,
    ⟨7297,8895218452,112419949,112419937,15407,1524312581⟩,
    ⟨7307,8896587938,112402644,112402631,15383,1524327964⟩,
    ⟨7309,8896861608,112399186,112399174,15379,1524343343⟩,
    ⟨7321,8898502076,112378465,112378453,15351,1524358694⟩,
    ⟨7331,8899867076,112361229,112361217,15327,1524374021⟩,
    ⟨7333,8900139852,112357786,112357773,15323,1524389344⟩,
    ⟨7349,8902319394,112330277,112330265,15286,1524404630⟩,
    ⟨7351,8902591504,112326844,112326831,15281,1524419911⟩,
    ⟨7369,8905037158,112295995,112295982,15239,1524435150⟩,
    ⟨7393,8908288748,112255006,112254993,15184,1524450334⟩,
    ⟨7411,8910720528,112224371,112224358,15143,1524465477⟩,
    ⟨7417,8911529808,112214179,112214167,15130,1524480607⟩,
    ⟨7433,8913684688,112187052,112187039,15094,1524495701⟩,
    ⟨7451,8916103396,112156618,112156606,15053,1524510754⟩,
    ⟨7457,8916908334,112146494,112146481,15040,1524525794⟩,
    ⟨7459,8917176502,112143121,112143109,15035,1524540829⟩,
    ⟨7477,8919586786,112112817,112112805,14995,1524555824⟩,
    ⟨7481,8920121614,112106095,112106083,14986,1524570810⟩,
    ⟨7487,8920923328,112096021,112096008,14973,1524585783⟩,
    ⟨7489,8921190418,112092664,112092652,14968,1524600751⟩,
    ⟨7499,8922524822,112075901,112075888,14946,1524615697⟩,
    ⟨7507,8923591060,112062509,112062497,14928,1524630625⟩,
    ⟨7517,8924922266,112045794,112045782,14906,1524645531⟩,
    ⟨7523,8925720136,112035779,112035766,14893,1524660424⟩,
    ⟨7529,8926517372,112025773,112025760,14880,1524675304⟩,
    ⟨7537,8927579370,112012446,112012434,14862,1524690166⟩,
    ⟨7541,8928109942,112005790,112005777,14853,1524705019⟩,
    ⟨7547,8928905278,111995813,111995801,14840,1524719859⟩,
    ⟨7549,8929170246,111992489,111992477,14836,1524734695⟩,
    ⟨7559,8930494048,111975888,111975876,14814,1524749509⟩,
    ⟨7561,8930758596,111972571,111972559,14810,1524764319⟩] : List PrimeWord).all rowOK = true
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
#print axioms words029
theorem prefixes029 : ((records.drop 928).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes029
theorem pairs029 : ((records.drop 928).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs029
end ButheRepair.FanPomerance.Finite.Data

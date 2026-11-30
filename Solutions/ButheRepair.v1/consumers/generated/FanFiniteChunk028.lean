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
theorem words028 : ((records.drop 896).take 32).all (rowOK) = true := by
  change ([⟨6977,8850374170,112989574,112989561,16195,1523791084⟩,
    ⟨6983,8851233770,112978601,112978588,16180,1523807264⟩,
    ⟨6991,8852378752,112963988,112963975,16159,1523823423⟩,
    ⟨6997,8853236630,112953041,112953029,16144,1523839567⟩,
    ⟨7001,8853808142,112945750,112945738,16133,1523855700⟩,
    ⟨7013,8855520718,112923908,112923895,16103,1523871803⟩,
    ⟨7019,8856375904,112913004,112912991,16087,1523887890⟩,
    ⟨7027,8857515016,112898483,112898470,16067,1523903957⟩,
    ⟨7039,8859221258,112876739,112876726,16036,1523919993⟩,
    ⟨7043,8859789362,112869501,112869489,16026,1523936019⟩,
    ⟨7057,8861775178,112844208,112844196,15991,1523952010⟩,
    ⟨7069,8863474172,112822578,112822565,15961,1523967971⟩,
    ⟨7079,8864887800,112804587,112804574,15936,1523983907⟩,
    ⟨7103,8868272374,112761535,112761522,15876,1523999783⟩,
    ⟨7109,8869116732,112750800,112750787,15861,1524015644⟩,
    ⟨7121,8870803310,112729363,112729350,15831,1524031475⟩,
    ⟨7127,8871645534,112718661,112718649,15816,1524047291⟩,
    ⟨7129,8871926116,112715096,112715084,15811,1524063102⟩,
    ⟨7151,8875007350,112675964,112675951,15757,1524078859⟩,
    ⟨7159,8876125450,112661770,112661758,15738,1524094597⟩,
    ⟨7177,8878636610,112629906,112629893,15694,1524110291⟩,
    ⟨7187,8880028984,112612246,112612233,15669,1524125960⟩,
    ⟨7193,8880863476,112601664,112601652,15655,1524141615⟩,
    ⟨7207,8882807920,112577015,112577003,15621,1524157236⟩,
    ⟨7211,8883362782,112569984,112569971,15611,1524172847⟩,
    ⟨7213,8883640098,112566470,112566457,15607,1524188454⟩,
    ⟨7219,8884471584,112555935,112555922,15592,1524204046⟩,
    ⟨7229,8885855860,112538400,112538388,15568,1524219614⟩,
    ⟨7237,8886961902,112524394,112524382,15549,1524235163⟩,
    ⟨7243,8887790628,112513902,112513890,15535,1524250698⟩,
    ⟨7247,8888342734,112506913,112506901,15525,1524266223⟩,
    ⟨7253,8889170320,112496439,112496426,15511,1524281734⟩] : List PrimeWord).all rowOK = true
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
#print axioms words028
theorem prefixes028 : ((records.drop 896).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes028
theorem pairs028 : ((records.drop 896).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs028
end ButheRepair.FanPomerance.Finite.Data

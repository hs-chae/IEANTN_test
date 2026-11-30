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
theorem words018 : ((records.drop 576).take 32).all (rowOK) = true := by
  change ([⟨4217,8346879124,119805258,119805244,28411,1516995422⟩,
    ⟨4219,8347353282,119798452,119798438,28395,1517023817⟩,
    ⟨4229,8349720708,119764485,119764472,28320,1517052137⟩,
    ⟨4231,8350193522,119757704,119757690,28305,1517080442⟩,
    ⟨4241,8352554240,119723856,119723843,28231,1517108673⟩,
    ⟨4243,8353025714,119717099,119717085,28216,1517136889⟩,
    ⟨4253,8355379766,119683370,119683356,28141,1517165030⟩,
    ⟨4259,8356789540,119663179,119663165,28097,1517193127⟩,
    ⟨4261,8357259024,119656457,119656443,28082,1517221209⟩,
    ⟨4271,8359603140,119622904,119622890,28009,1517249218⟩,
    ⟨4273,8360071306,119616205,119616191,27994,1517277212⟩,
    ⟨4283,8362408850,119582769,119582755,27921,1517305133⟩,
    ⟨4289,8363808754,119562753,119562740,27877,1517333010⟩,
    ⟨4297,8365672254,119536120,119536106,27819,1517360829⟩,
    ⟨4327,8372629610,119436790,119436776,27603,1517388432⟩,
    ⟨4337,8374938014,119403869,119403856,27532,1517415964⟩,
    ⟨4339,8375399054,119397297,119397283,27518,1517443482⟩,
    ⟨4349,8377701082,119364488,119364475,27447,1517470929⟩,
    ⟨4357,8379538896,119338309,119338295,27391,1517498320⟩,
    ⟨4363,8380915044,119318714,119318700,27348,1517525668⟩,
    ⟨4373,8383204422,119286129,119286115,27278,1517552946⟩,
    ⟨4391,8387312142,119227708,119227694,27153,1517580099⟩,
    ⟨4397,8388677640,119208300,119208287,27112,1517607211⟩,
    ⟨4409,8391403056,119169583,119169569,27029,1517634240⟩,
    ⟨4421,8394121066,119130996,119130982,26947,1517661187⟩,
    ⟨4423,8394573346,119124578,119124564,26933,1517688120⟩,
    ⟨4441,8398634724,119066972,119066958,26811,1517714931⟩,
    ⟨4447,8399984860,119047834,119047820,26771,1517741702⟩,
    ⟨4451,8400883938,119035093,119035080,26744,1517768446⟩,
    ⟨4457,8402231042,119016009,119015995,26704,1517795150⟩,
    ⟨4463,8403576332,118996956,118996942,26663,1517821813⟩,
    ⟨4481,8407601384,118939988,118939974,26544,1517848357⟩] : List PrimeWord).all rowOK = true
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
#print axioms words018
theorem prefixes018 : ((records.drop 576).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes018
theorem pairs018 : ((records.drop 576).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs018
end ButheRepair.FanPomerance.Finite.Data

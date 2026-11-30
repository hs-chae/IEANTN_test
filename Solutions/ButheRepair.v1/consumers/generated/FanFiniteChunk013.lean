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
theorem words013 : ((records.drop 416).take 32).all (rowOK) = true := by
  change ([⟨2879,7965198170,125546155,125546140,43608,1511410774⟩,
    ⟨2887,7967973058,125502433,125502418,43472,1511454246⟩,
    ⟨2897,7971430876,125447993,125447978,43303,1511497549⟩,
    ⟨2903,7973499844,125415442,125415427,43203,1511540752⟩,
    ⟨2909,7975564536,125382974,125382959,43102,1511583854⟩,
    ⟨2917,7978310848,125339815,125339800,42969,1511626823⟩,
    ⟨2927,7981733164,125286073,125286058,42804,1511669627⟩,
    ⟨2939,7985824544,125221885,125221870,42607,1511712234⟩,
    ⟨2953,7990576758,125147412,125147397,42380,1511754614⟩,
    ⟨2957,7991930398,125126215,125126200,42316,1511796930⟩,
    ⟨2963,7993957424,125094487,125094472,42219,1511839149⟩,
    ⟨2969,7995980354,125062839,125062824,42123,1511881272⟩,
    ⟨2971,7996653754,125052307,125052292,42091,1511923363⟩,
    ⟨2999,8006034054,124905789,124905774,41650,1511965013⟩,
    ⟨3001,8006700722,124895389,124895374,41618,1512006631⟩,
    ⟨3011,8010027406,124843518,124843503,41463,1512048094⟩,
    ⟨3019,8012680806,124802176,124802162,41339,1512089433⟩,
    ⟨3023,8014004872,124781557,124781542,41278,1512130711⟩,
    ⟨3037,8018625342,124709656,124709641,41064,1512171775⟩,
    ⟨3041,8019941564,124689188,124689173,41003,1512212778⟩,
    ⟨3049,8022568824,124648355,124648340,40882,1512253660⟩,
    ⟨3061,8026496818,124587354,124587340,40702,1512294362⟩,
    ⟨3067,8028455042,124556966,124556951,40612,1512334974⟩,
    ⟨3079,8032360022,124496412,124496397,40435,1512375409⟩,
    ⟨3083,8033658308,124476293,124476278,40376,1512415785⟩,
    ⟨3089,8035602570,124446175,124446160,40287,1512456072⟩,
    ⟨3109,8042056290,124346307,124346293,39996,1512496068⟩,
    ⟨3119,8045267592,124296674,124296659,39852,1512535920⟩,
    ⟨3121,8045908618,124286771,124286756,39823,1512575743⟩,
    ⟨3137,8051022086,124207833,124207818,39595,1512615338⟩,
    ⟨3163,8059276102,124080624,124080609,39229,1512654567⟩,
    ⟨3167,8060539926,124061169,124061154,39174,1512693741⟩] : List PrimeWord).all rowOK = true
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
#print axioms words013
theorem prefixes013 : ((records.drop 416).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes013
theorem pairs013 : ((records.drop 416).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs013
end ButheRepair.FanPomerance.Finite.Data

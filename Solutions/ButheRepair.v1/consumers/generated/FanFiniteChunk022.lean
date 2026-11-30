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
theorem words022 : ((records.drop 704).take 32).all (rowOK) = true := by
  change ([⟨5323,8579792202,116552940,116552927,21897,1520185916⟩,
    ⟨5333,8581669080,116527449,116527436,21851,1520207767⟩,
    ⟨5347,8584290804,116491860,116491847,21787,1520229554⟩,
    ⟨5351,8585038608,116481713,116481700,21769,1520251323⟩,
    ⟨5381,8590629378,116405907,116405894,21633,1520272956⟩,
    ⟨5387,8591743788,116390808,116390795,21606,1520294562⟩,
    ⟨5393,8592856964,116375730,116375717,21580,1520316142⟩,
    ⟨5399,8593968898,116360673,116360660,21553,1520337695⟩,
    ⟨5407,8595449558,116340629,116340615,21517,1520359212⟩,
    ⟨5413,8596558616,116325619,116325606,21491,1520380703⟩,
    ⟨5417,8597297306,116315624,116315611,21473,1520402176⟩,
    ⟨5419,8597666446,116310630,116310617,21464,1520423640⟩,
    ⟨5431,8599878426,116280714,116280701,21411,1520445051⟩,
    ⟨5437,8600982586,116265786,116265773,21385,1520466436⟩,
    ⟨5441,8601718014,116255846,116255833,21367,1520487803⟩,
    ⟨5443,8602085526,116250879,116250866,21358,1520509161⟩,
    ⟨5449,8603187254,116235992,116235979,21332,1520530493⟩,
    ⟨5471,8607216560,116181578,116181565,21236,1520551729⟩,
    ⟨5477,8608312650,116166785,116166772,21210,1520572939⟩,
    ⟨5479,8608677752,116161858,116161845,21202,1520594141⟩,
    ⟨5483,8609407544,116152012,116151998,21185,1520615326⟩,
    ⟨5501,8612685040,116107811,116107798,21107,1520636433⟩,
    ⟨5503,8613048546,116102910,116102897,21099,1520657532⟩,
    ⟨5507,8613775160,116093117,116093104,21082,1520678614⟩,
    ⟨5519,8615951830,116063788,116063775,21030,1520699644⟩,
    ⟨5521,8616314150,116058907,116058894,21022,1520720666⟩,
    ⟨5527,8617400318,116044279,116044266,20996,1520741662⟩,
    ⟨5531,8618123778,116034537,116034524,20979,1520762641⟩,
    ⟨5557,8622813540,115971429,115971415,20870,1520783511⟩,
    ⟨5563,8623892678,115956917,115956904,20845,1520804356⟩,
    ⟨5569,8624970650,115942424,115942411,20820,1520825176⟩,
    ⟨5573,8625688658,115932773,115932760,20803,1520845979⟩] : List PrimeWord).all rowOK = true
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
#print axioms words022
theorem prefixes022 : ((records.drop 704).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes022
theorem pairs022 : ((records.drop 704).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs022
end ButheRepair.FanPomerance.Finite.Data

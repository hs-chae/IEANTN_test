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
theorem words038 : ((records.drop 1216).take 13).all (rowOK) = true := by
  change ([⟨9859,9196139882,108741278,108741267,11030,1528030794⟩,
    ⟨9871,9197356302,108726896,108726885,11015,1528041809⟩,
    ⟨9883,9198571246,108712536,108712524,11000,1528052809⟩,
    ⟨9887,9198975900,108707754,108707742,10996,1528063805⟩,
    ⟨9901,9200390898,108691035,108691023,10978,1528074783⟩,
    ⟨9907,9200996714,108683878,108683866,10971,1528085754⟩,
    ⟨9923,9202610432,108664820,108664808,10951,1528096705⟩,
    ⟨9929,9203214906,108657683,108657671,10944,1528107649⟩,
    ⟨9931,9203416314,108655305,108655293,10942,1528118591⟩,
    ⟨9941,9204422756,108643424,108643412,10929,1528129520⟩,
    ⟨9949,9205227180,108633930,108633918,10920,1528140440⟩,
    ⟨9967,9207034774,108612602,108612591,10898,1528151338⟩,
    ⟨9973,9207636580,108605503,108605492,10890,1528162228⟩] : List PrimeWord).all rowOK = true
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
    decide +kernel, by
    unfold rowOK
    apply decide_eq_true
    refine ⟨by norm_num, ?_⟩
    decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms words038
theorem prefixes038 : ((records.drop 1216).take 13).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes038
theorem pairs038 : ((records.drop 1216).take 13).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs038
end ButheRepair.FanPomerance.Finite.Data

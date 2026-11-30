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
theorem words036 : ((records.drop 1152).take 32).all (rowOK) = true := by
  change ([⟨9319,9139810464,109411460,109411448,11741,1527302881⟩,
    ⟨9323,9140239602,109406323,109406311,11736,1527314617⟩,
    ⟨9337,9141740138,109388365,109388353,11716,1527326333⟩,
    ⟨9341,9142168450,109383240,109383228,11711,1527338044⟩,
    ⟨9343,9142382538,109380678,109380667,11708,1527349752⟩,
    ⟨9349,9143024522,109372998,109372986,11699,1527361451⟩,
    ⟨9371,9145374950,109344889,109344877,11669,1527373120⟩,
    ⟨9377,9146015020,109337236,109337224,11661,1527384781⟩,
    ⟨9391,9147506920,109319404,109319392,11641,1527396422⟩,
    ⟨9397,9148145628,109311772,109311760,11633,1527408055⟩,
    ⟨9403,9148783926,109304145,109304133,11625,1527419680⟩,
    ⟨9413,9149846850,109291447,109291436,11611,1527431291⟩,
    ⟨9419,9150484064,109283837,109283825,11603,1527442894⟩,
    ⟨9421,9150696376,109281301,109281289,11600,1527454494⟩,
    ⟨9431,9151757274,109268633,109268621,11587,1527466081⟩,
    ⟨9433,9151969318,109266101,109266089,11584,1527477665⟩,
    ⟨9437,9152393272,109261040,109261028,11578,1527489243⟩,
    ⟨9439,9152605180,109258510,109258498,11576,1527500819⟩,
    ⟨9461,9154933222,109230726,109230715,11546,1527512365⟩,
    ⟨9463,9155144596,109228204,109228193,11543,1527523908⟩,
    ⟨9467,9155567204,109223163,109223151,11538,1527535446⟩,
    ⟨9473,9156200786,109215605,109215593,11530,1527546976⟩,
    ⟨9479,9156833962,109208053,109208041,11522,1527558498⟩,
    ⟨9491,9158099118,109192966,109192954,11505,1527570003⟩,
    ⟨9497,9158731098,109185431,109185420,11497,1527581500⟩,
    ⟨9511,9160204160,109167873,109167861,11479,1527592979⟩,
    ⟨9521,9161255022,109155351,109155339,11465,1527604444⟩,
    ⟨9533,9162514602,109140345,109140333,11449,1527615893⟩,
    ⟨9539,9163143798,109132851,109132839,11441,1527627334⟩,
    ⟨9547,9163982108,109122867,109122856,11431,1527638765⟩,
    ⟨9551,9164401000,109117880,109117868,11425,1527650190⟩,
    ⟨9587,9168163150,109073103,109073091,11378,1527661568⟩] : List PrimeWord).all rowOK = true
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
#print axioms words036
theorem prefixes036 : ((records.drop 1152).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes036
theorem pairs036 : ((records.drop 1152).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs036
end ButheRepair.FanPomerance.Finite.Data

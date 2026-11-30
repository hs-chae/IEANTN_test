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
theorem words025 : ((records.drop 800).take 32).all (rowOK) = true := by
  change ([⟨6143,8723068368,114638561,114638548,18662,1522125039⟩,
    ⟨6151,8724369816,114621460,114621447,18635,1522143674⟩,
    ⟨6163,8726318816,114595859,114595847,18595,1522162269⟩,
    ⟨6173,8727940090,114574572,114574560,18561,1522180830⟩,
    ⟨6197,8731820452,114523656,114523644,18481,1522199311⟩,
    ⟨6199,8732143134,114519424,114519412,18474,1522217785⟩,
    ⟨6203,8732788192,114510965,114510952,18461,1522236246⟩,
    ⟨6211,8734077060,114494067,114494054,18435,1522254681⟩,
    ⟨6217,8735042622,114481411,114481398,18415,1522273096⟩,
    ⟨6221,8735685810,114472982,114472969,18402,1522291498⟩,
    ⟨6229,8736970954,114456144,114456131,18375,1522309873⟩,
    ⟨6247,8739856492,114418355,114418342,18316,1522328189⟩,
    ⟨6257,8741455982,114397419,114397406,18284,1522346473⟩,
    ⟨6263,8742414450,114384877,114384865,18264,1522364737⟩,
    ⟨6269,8743371998,114372350,114372338,18245,1522382982⟩,
    ⟨6271,8743690976,114368178,114368165,18238,1522401220⟩,
    ⟨6277,8744647308,114355670,114355658,18219,1522419439⟩,
    ⟨6287,8746239158,114334857,114334844,18186,1522437625⟩,
    ⟨6299,8748146036,114309935,114309922,18148,1522455773⟩,
    ⟨6301,8748463494,114305787,114305774,18141,1522473914⟩,
    ⟨6311,8750049288,114285071,114285058,18109,1522492023⟩,
    ⟨6317,8750999556,114272661,114272648,18090,1522510113⟩,
    ⟨6323,8751948924,114260265,114260252,18071,1522528184⟩,
    ⟨6329,8752897390,114247884,114247871,18052,1522546236⟩,
    ⟨6337,8754160618,114231398,114231385,18027,1522564263⟩,
    ⟨6343,8755106988,114219050,114219037,18008,1522582271⟩,
    ⟨6353,8756682288,114198503,114198490,17976,1522600247⟩,
    ⟨6359,8757626276,114186193,114186180,17957,1522618204⟩,
    ⟨6361,8757940744,114182093,114182080,17951,1522636155⟩,
    ⟨6367,8758883548,114169802,114169790,17932,1522654087⟩,
    ⟨6373,8759825464,114157526,114157513,17913,1522672000⟩,
    ⟨6379,8760766492,114145264,114145251,17894,1522689894⟩] : List PrimeWord).all rowOK = true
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
#print axioms words025
theorem prefixes025 : ((records.drop 800).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes025
theorem pairs025 : ((records.drop 800).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs025
end ButheRepair.FanPomerance.Finite.Data

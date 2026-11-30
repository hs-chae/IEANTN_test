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
theorem words019 : ((records.drop 608).take 32).all (rowOK) = true := by
  change ([⟨4483,8408047614,118933675,118933662,26530,1517874887⟩,
    ⟨4493,8410275780,118902166,118902152,26464,1517901351⟩,
    ⟨4507,8413386892,118858198,118858184,26372,1517927723⟩,
    ⟨4513,8414717270,118839406,118839393,26333,1517954056⟩,
    ⟨4517,8415603204,118826896,118826882,26307,1517980363⟩,
    ⟨4519,8416045880,118820646,118820632,26294,1518006657⟩,
    ⟨4523,8416930640,118808155,118808142,26268,1518032925⟩,
    ⟨4547,8422222824,118733501,118733488,26113,1518059038⟩,
    ⟨4549,8422662578,118727302,118727288,26100,1518085138⟩,
    ⟨4561,8425297046,118690178,118690164,26023,1518111161⟩,
    ⟨4567,8426611684,118671661,118671647,25985,1518137146⟩,
    ⟨4583,8430108956,118622429,118622416,25884,1518163030⟩,
    ⟨4591,8431853014,118597893,118597880,25833,1518188863⟩,
    ⟨4597,8433159066,118579526,118579512,25795,1518214658⟩,
    ⟨4603,8434463414,118561188,118561175,25758,1518240416⟩,
    ⟨4621,8438366280,118506352,118506338,25646,1518266062⟩,
    ⟨4637,8441822754,118457830,118457816,25547,1518291609⟩,
    ⟨4639,8442253974,118451779,118451766,25534,1518317143⟩,
    ⟨4643,8443115858,118439688,118439674,25510,1518342653⟩,
    ⟨4649,8444407290,118421574,118421561,25473,1518368126⟩,
    ⟨4651,8444837398,118415543,118415529,25461,1518393587⟩,
    ⟨4657,8446126612,118397468,118397454,25424,1518419011⟩,
    ⟨4663,8447414166,118379422,118379408,25387,1518444398⟩,
    ⟨4673,8449556412,118349409,118349395,25327,1518469725⟩,
    ⟨4679,8450839558,118331439,118331425,25290,1518495015⟩,
    ⟨4691,8453400926,118295585,118295571,25218,1518520233⟩,
    ⟨4703,8455955752,118259844,118259830,25146,1518545379⟩,
    ⟨4721,8459775788,118206443,118206429,25039,1518570418⟩,
    ⟨4723,8460199340,118200525,118200512,25027,1518595445⟩,
    ⟨4729,8461468912,118182790,118182777,24992,1518620437⟩,
    ⟨4733,8462314398,118170982,118170969,24968,1518645405⟩,
    ⟨4751,8466110270,118117999,118117985,24862,1518670267⟩] : List PrimeWord).all rowOK = true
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
#print axioms words019
theorem prefixes019 : ((records.drop 608).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes019
theorem pairs019 : ((records.drop 608).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs019
end ButheRepair.FanPomerance.Finite.Data

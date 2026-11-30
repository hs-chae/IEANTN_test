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
theorem words016 : ((records.drop 512).take 32).all (rowOK) = true := by
  change ([⟨3673,8208763924,121821021,121821007,33167,1515030805⟩,
    ⟨3677,8209852356,121804871,121804856,33127,1515063932⟩,
    ⟨3691,8213652580,121748515,121748501,32986,1515096918⟩,
    ⟨3697,8215276834,121724444,121724430,32926,1515129844⟩,
    ⟨3701,8216358208,121708423,121708409,32886,1515162730⟩,
    ⟨3709,8218517452,121676447,121676433,32806,1515195536⟩,
    ⟨3719,8221209968,121636597,121636583,32707,1515228243⟩,
    ⟨3727,8223358776,121604813,121604798,32629,1515260872⟩,
    ⟨3733,8224967354,121581030,121581016,32570,1515293442⟩,
    ⟨3739,8226573350,121557295,121557281,32511,1515325953⟩,
    ⟨3761,8232440032,121470670,121470655,32298,1515358251⟩,
    ⟨3767,8234034082,121447154,121447140,32240,1515390491⟩,
    ⟨3769,8234564866,121439326,121439311,32221,1515422712⟩,
    ⟨3779,8237214578,121400262,121400247,32125,1515454837⟩,
    ⟨3793,8240912418,121345787,121345773,31993,1515486830⟩,
    ⟨3797,8241966432,121330269,121330255,31955,1515518785⟩,
    ⟨3803,8243545382,121307030,121307015,31898,1515550683⟩,
    ⟨3821,8248267324,121237584,121237570,31730,1515582413⟩,
    ⟨3823,8248790610,121229893,121229879,31711,1515614124⟩,
    ⟨3833,8251402944,121191513,121191498,31618,1515645742⟩,
    ⟨3847,8255048780,121137988,121137974,31489,1515677231⟩,
    ⟨3851,8256088008,121122740,121122726,31453,1515708684⟩,
    ⟨3853,8256607222,121115124,121115109,31434,1515740118⟩,
    ⟨3863,8259199236,121077114,121077099,31343,1515771461⟩,
    ⟨3877,8262816812,121024104,121024090,31216,1515802677⟩,
    ⟨3881,8263848008,121009002,121008988,31180,1515833857⟩,
    ⟨3889,8265907208,120978857,120978843,31108,1515864965⟩,
    ⟨3907,8270524970,120911309,120911295,30948,1515895913⟩,
    ⟨3911,8271548250,120896351,120896337,30912,1515926825⟩,
    ⟨3917,8273081208,120873950,120873936,30859,1515957684⟩,
    ⟨3919,8273591670,120866492,120866478,30842,1515988526⟩,
    ⟨3923,8274611822,120851591,120851577,30806,1516019332⟩] : List PrimeWord).all rowOK = true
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
#print axioms words016
theorem prefixes016 : ((records.drop 512).take 32).all (prefixOK records) = true := by
  decide +kernel
#print axioms prefixes016
theorem pairs016 : ((records.drop 512).take 32).all (selectedOK records) = true := by
  decide +kernel
#print axioms pairs016
end ButheRepair.FanPomerance.Finite.Data

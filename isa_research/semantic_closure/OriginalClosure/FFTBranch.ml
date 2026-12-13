(* The adjacent CMP and the downstream conditional branch, from their actual
   original s2n decoder leaves. *)
let FFT_CMP_DECODE = isa_decode 0xeb15011f;;
let FFT_BLE_DECODE = isa_decode 0x5400006d;;
let fft_fetched w = CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV) (MATCH_MP ISA_FETCH_SOME w);;
let FFT_CMP_FULL =
  let eq = REWRITE_RULE[SHIFTEDREG_TRIVIAL;arm_SUBS;LET_DEF;LET_END_DEF;SEQ;assign;WRITE_ENTIRETY]
      (fft_fetched FFT_CMP_DECODE) in
  CONV_RULE (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) eq;;
let FFT_CMP_SIGNED = prove
 (`!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 3944022303) /\ arm s t
    ==> (condition_semantics Condition_LE t <=> ival(read X8 s) <= ival(read X21 s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`;`t:armstate`] FFT_CMP_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[condition_semantics] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  MP_TAC(ISPEC `read X8 s:int64` VAL_BOUND) THEN
  MP_TAC(ISPEC `read X21 s:int64` VAL_BOUND) THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0;ival;VAL_WORD_SUB_CASES;DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC INT_RED_CONV)) THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let FFT_MASK_REGS = prove
 (`!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 2453731592) /\ arm s t
   ==> read X8 t = word_and (read X8 s) (word 9223372036854775807) /\ read X21 t = read X21 s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`;`t:armstate`] FFT_MASK_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]);;

let FFT_MASK_UNSIGNED_IVAL = prove
 (`!v:int64. ival(word_and v (word 9223372036854775807)) =
                &(val(word_and v (word 9223372036854775807)))`,
  GEN_TAC THEN REWRITE_TAC[ival;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM(ARITH_RULE `2 EXP 63 - 1 = 9223372036854775807`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT_EQ;ARITH_EQ]);;

let FFT_TWO_FINITE = prove
 (`!s u t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 2453731592) /\
    aligned_bytes_loaded u (read PC u) (bytelist_of_num 4 3944022303) /\
    arm s u /\ arm u t /\ read X21 s = word 9218868437227405311
    ==> (condition_semantics Condition_LE t <=>
        ~(val(read X8 s) DIV 4503599627370496 MOD 2048 = 2047))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`;`u:armstate`] FFT_MASK_REGS) THEN
  MP_TAC(SPECL [`u:armstate`;`t:armstate`] FFT_CMP_SIGNED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[FFT_MASK_UNSIGNED_IVAL] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[INT_OF_NUM_LE;FFT_MASK_FINITE]);;

let FFT_BLE_OUTCOME = prove
 (`!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 1409286253)
     ==> (arm s t <=>
       let p = condition_semantics Condition_LE s in
       let target = if p then word_add (read PC s) (word 12) else word_add (read PC s) (word 4) in
       write events (CONS (EventJump (read PC s,target,p)) (read events s))
         (write PC target (write PC (word_add (read PC s) (word 4)) s)) = t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:armstate`;`t:armstate`] (fft_fetched FFT_BLE_DECODE)) THEN
  ASM_REWRITE_TAC[arm_Bcond;LET_DEF;LET_END_DEF;SEQ;assign;WRITE_ENTIRETY;condition_semantics] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y = x`] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

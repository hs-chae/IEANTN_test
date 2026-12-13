(* The full architectural HINT encoding has seven immediate bits. No state,
   prior trace or agreement predicate participates in this support partition. *)
let CLOSURE_HINT_DOMAIN = prove
 (`!f:7 word. decode(word(3573751839 + 32 * val f)) =
    if f = word 0 then SOME arm_NOP
    else if f = word 34 then SOME arm_BTI else NONE`,
  REWRITE_TAC[FORALL_VAL_GEN] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN
  PURE_REWRITE_TAC (List.init 128 (fun f -> isa_decode (0xd503201f + 32 * f))) THEN
  REWRITE_TAC[]);;

let CLOSURE_HINT_STEP = prove
 (`!f:7 word. !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3573751839 + 32 * val f):int32)))
    ==> (arm s t <=>
      (f = word 0 \/ f = word 34) /\
      write PC (word_add (read PC s) (word 4)) s = t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `f:7 word` CLOSURE_HINT_DOMAIN) THEN
  ASM_CASES_TAC `f:7 word = word 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MP_TAC o MATCH_MP ISA_FETCH_SOME) THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN
    ASM_REWRITE_TAC[arm_NOP] THEN ASM_MESON_TAC[];
    ASM_CASES_TAC `f:7 word = word 34` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(MP_TAC o MATCH_MP ISA_FETCH_SOME) THEN
      DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN
      ASM_REWRITE_TAC[arm_BTI] THEN ASM_MESON_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP ISA_FETCH_NONE) THEN
      DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN ASM_REWRITE_TAC[]]]);;

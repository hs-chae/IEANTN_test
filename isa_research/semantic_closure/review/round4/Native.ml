let round4_ret_entry = new_definition
 `round4_ret_entry e = armstate_RECORD (word 0) (\i. word 0) (\i. word 0) (word 0)
    (write (bytes(word 0,4)) (val(word 0xd65f03e0:int32)) (\i. word 0)) e`;;

let ROUND4_RET_ENTRY = prove
 (`!e. let s = round4_ret_entry e in
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3596550144 + val(word 31:5 word) * 2 EXP 5):int32))) /\
    read PC s = word 0 /\ read (XREG' (word 31)) s = word 0 /\ read events s = e`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;round4_ret_entry;armstate_COMPONENTS;
    CLOSURE_ARM_READS;aligned_bytes_loaded;VAL_WORD_0;DIVIDES_0;bytes_loaded;LENGTH_BYTELIST_OF_NUM;
    READ_BYTELIST_EQ_BYTES;NUM_OF_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[READ_WRITE_BYTES;DIMINDEX_64;ARITH_RULE `4 <= 2 EXP 64`] THEN
  CONV_TAC(TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN REWRITE_TAC[]);;

let ROUND4_RET_STEP = prove
 (`!e t. arm (round4_ret_entry e) t <=> t = round4_ret_entry (CONS (EventJump(word 0,word 0,T)) e)`,
  REPEAT GEN_TAC THEN
  MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF](SPEC_ALL ROUND4_RET_ENTRY)) THEN
  STRIP_TAC THEN
  let s = `round4_ret_entry e` in
  MP_TAC(SPECL [`word 31:5 word`;s;`t:armstate`] CLOSURE_RET_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[round4_ret_entry] THEN
  ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN REWRITE_TAC[armstate_COMPONENTS] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[armstate_COMPONENTS]);;

let round4_history = new_recursive_definition num_RECURSION
 `(round4_history 0 e = e) /\
  (round4_history (SUC n) e = round4_history n (CONS (EventJump(word 0,word 0,T)) e))`;;

let ROUND4_RET_ALL = prove
 (`!n e t. steps arm n (round4_ret_entry e) t <=> t = round4_ret_entry (round4_history n e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
    [REWRITE_TAC[STEPS_TRIVIAL;round4_history] THEN MESON_TAC[];
     ASM_REWRITE_TAC[round4_history;ARITH_RULE `SUC n = 1+n`;STEPS_STEP;ROUND4_RET_STEP] THEN
     ASM_MESON_TAC[]]);;

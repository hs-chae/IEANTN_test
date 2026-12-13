(* A concrete shared PC, event history and complete little-endian code memory.
   The two words are 0x14000000 (B #0) and 0x14000001 (B #4). *)
let review_branch_entry = new_definition
 `review_branch_entry (s:armstate) w =
    write memory (write (bytes(word 0,4)) (val(w:int32)) (read memory s))
      (write events [] (write PC (word 0) s))`;;

let REVIEW_BRANCH_ENTRY = prove
 (`!s w. read PC (review_branch_entry s w) = word 0 /\
         read events (review_branch_entry s w) = [] /\
         aligned_bytes_loaded (review_branch_entry s w) (word 0)
           (bytelist_of_num 4 (val(w:int32)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[review_branch_entry;aligned_bytes_loaded;
    VAL_WORD_0;DIVIDES_0;bytes_loaded;LENGTH_BYTELIST_OF_NUM;
    READ_BYTELIST_EQ_BYTES;NUM_OF_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  SIMP_TAC[READ_WRITE_BYTES;DIMINDEX_64;ARITH_RULE `4 <= 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let review_branch_history f word target =
  let rhs = Printf.sprintf
    "!s. let x = review_branch_entry s (word %d:int32) in
     (?t. arm x t) /\\ (!t. arm x t ==>
       read events t = [EventJump (word 0, word %d,T)] /\\
       read PC t = word %d)" word target target in
  prove(parse_term rhs,GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    MP_TAC(SPECL [mk_comb(`word:num->26 word`,mk_small_numeral f);
      vsubst [mk_small_numeral word,`w:num`] `review_branch_entry s (word w:int32)`]
      CLOSURE_B_OUTCOME) THEN
    CONV_TAC(TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[REVIEW_BRANCH_ENTRY;LET_DEF;LET_END_DEF;
      CONV_RULE (TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))
        (SPECL [`s:armstate`;mk_comb(`word:num->int32`,mk_small_numeral word)] REVIEW_BRANCH_ENTRY)] THEN
    CONV_TAC(TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    MESON_TAC[]);;

let REVIEW_B_SAME = review_branch_history 0 335544320 0;;
let REVIEW_B_NEXT = review_branch_history 1 335544321 4;;

let REVIEW_B_EVENT_SEPARATION = prove
 (`~([EventJump(word 0,word 0,T)] = [EventJump(word 0,word 4,T)])`,
  REWRITE_TAC[CONS_11;injectivity "address_uarch_event";PAIR_EQ] THEN CONV_TAC WORD_REDUCE_CONV);;

let REVIEW_ALL_B = prove
 (`!s:armstate. !u:26 word.
    let x = review_branch_entry s (word (335544320 + val u):int32) in
    let target = word_sx (word(val u * 4):28 word):int64 in
    (?t. arm x t) /\ (!t. arm x t ==>
      read events t = [EventJump(word 0,target,T)] /\ read PC t = target)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`u:26 word`;`review_branch_entry s (word(335544320 + val(u:26 word)):int32)`]
    CLOSURE_B_OUTCOME) THEN
  REWRITE_TAC[REVIEW_BRANCH_ENTRY;LET_DEF;LET_END_DEF;WORD_ADD_0] THEN MESON_TAC[]);;

let REVIEW_B_TARGET_INJECTIVE = prove
 (`!u v:26 word.
    (word_sx (word(val u * 4):28 word):int64) = word_sx (word(val v * 4):28 word)
    ==> u = v`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `ival:int64->int`) THEN
  REWRITE_TAC[CLOSURE_BRANCH_OFFSET_SIGNED;GSYM VAL_EQ] THEN
  MP_TAC(ISPEC `u:26 word` VAL_BOUND) THEN MP_TAC(ISPEC `v:26 word` VAL_BOUND) THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

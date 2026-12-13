(* Any prior event history, and either an overlapping or separate data address. *)
let round3_store_entry = new_definition
 `round3_store_entry (a:int64) e = armstate_RECORD (word 0)
   (\i. if i = word 4 then a else if i = word 11 then word 84 else word 0)
   (\i. word 0) (word 0)
   (\i. if i = word 0 then word 139 else if i = word 1 then word 120 else
        if i = word 2 then word 32 else if i = word 3 then word 248 else word 0) e`;;

let ROUND3_FETCH = prove
 (`!a e. let s = round3_store_entry a e in
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word 4162877579:int32))) /\
    read PC s = word 0 /\ read X4 s = a /\ read X0 s = word 0 /\ read events s = e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;CLOSURE_SITE_STR_BYTES;round3_store_entry;
    armstate_COMPONENTS;X4;X0;XREG;READ_COMPONENT_COMPOSE;READ_ELEMENT;ARITH] THEN
  CONV_TAC(TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[DIVIDES_0]);;

let ROUND3_CONCRETE_STEP =
  let facts = CONJUNCTS(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL ROUND3_FETCH)) in
  let image,coordinates = hd facts,tl facts in
  let s = rand (rator (rator (concl image))) in
  let full = MATCH_MP (SPECL [s;`t:armstate`] CLOSURE_SITE_STR_FULL) image in
  let reduced = CONV_RULE(TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV))
    (REWRITE_RULE coordinates full) in
  GEN_ALL(REWRITE_RULE[WORD_ADD_0] reduced);;

let ROUND3_NATIVE_STORE = prove
 (`!a e. let s = round3_store_entry a e in
     (?t. arm s t) /\ (!t u. arm s t /\ arm s u ==> t = u) /\
     (!t. arm s t ==> read PC t = word 4 /\ read events t = CONS (EventStore(a,8)) e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[ROUND3_CONCRETE_STEP] THEN MESON_TAC[];
     REWRITE_TAC[ROUND3_CONCRETE_STEP] THEN MESON_TAC[];
     GEN_TAC THEN REWRITE_TAC[ROUND3_CONCRETE_STEP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]]);;

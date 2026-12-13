(* Native four-bit flag and condition coordinates, including both AL and NV. *)
let closure_pack_nzcv = new_definition
 `closure_pack_nzcv n z c v :4 word =
    word(8*bitval n + 4*bitval z + 2*bitval c + bitval v)`;;

let CLOSURE_PACK_BITS = prove
 (`!n z c v. bit 3 (closure_pack_nzcv n z c v)=n /\
            bit 2 (closure_pack_nzcv n z c v)=z /\
            bit 1 (closure_pack_nzcv n z c v)=c /\
            bit 0 (closure_pack_nzcv n z c v)=v`,
  REWRITE_TAC[FORALL_BOOL_THM;closure_pack_nzcv;BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN REWRITE_TAC[]);;

let CLOSURE_FLAGS_PACKED = prove
 (`!f:4 word. closure_pack_nzcv (bit 3 f) (bit 2 f) (bit 1 f) (bit 0 f)=f`,
  GEN_TAC THEN GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN REWRITE_TAC[DIMINDEX_4] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[CLOSURE_PACK_BITS]);;

let closure_test_cc = new_definition
 `closure_test_cc (cc:4 word) (f:4 word) <=>
  let n=bit 3 f and z=bit 2 f and c=bit 1 f and v=bit 0 f in
  let k=val cc in
  if k=0 then z else if k=1 then ~z else if k=2 then c else if k=3 then ~c else
  if k=4 then n else if k=5 then ~n else if k=6 then v else if k=7 then ~v else
  if k=8 then c /\ ~z else if k=9 then ~(c /\ ~z) else if k=10 then (n=v)
  else if k=11 then ~(n=v) else if k=12 then ~z /\ (n=v) else if k=13 then ~(~z /\ (n=v))
  else T`;;

let CLOSURE_CONDITION_ALL = prove
 (`!cc:4 word. !s. condition_semantics (Condition cc) s <=> closure_test_cc cc (read flags s)`,
  ONCE_REWRITE_TAC[FORALL_VAL_GEN] THEN REWRITE_TAC[DIMINDEX_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[REWRITE_RULE CONDITION_CLAUSES condition_semantics;closure_test_cc;VAL_WORD;DIMINDEX_4;
              LET_DEF;LET_END_DEF;CLOSURE_ARM_READS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CLOSURE_WRITE_NZCV = prove
 (`!n z c v s. write VF v (write CF c (write ZF z (write NF n s))) =
    write flags (closure_pack_nzcv n z c v) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NF;ZF;CF;VF;WRITE_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[] THEN GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN REWRITE_TAC[DIMINDEX_4] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[CLOSURE_PACK_BITS;GSYM READ_BITELEMENT;
      READ_WRITE_BITELEMENT_GEN;DIMINDEX_4] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let closure_cond_flags = new_definition
 `closure_cond_flags sub (x:N word) y =
    let d=if sub then word_sub x y else word_add x y in
    closure_pack_nzcv (ival d < &0) (val d = 0)
      (if sub then &(val x) - &(val y):int = &(val d) else ~(val x + val y = val d))
      (if sub then ~(ival x - ival y = ival d) else ~(ival x + ival y = ival d))`;;

let closure_cond_actions action sub =
  let tag = if sub then "T" else "F" in
  let name = if sub then "CCMP" else "CCMN" in
  let goal=Printf.sprintf "!rn rm:(armstate,N word)component. !cc nzcv s t.
    arm_%s rn rm nzcv (Condition cc) s t <=>
    t=write flags (if closure_test_cc cc (read flags s)
                  then closure_cond_flags %s (read rn s) (read rm s) else nzcv) s" name tag in
  prove(parse_term goal,REPEAT GEN_TAC THEN REWRITE_TAC[action;LET_DEF;LET_END_DEF;SEQ;assign;CLOSURE_CONDITION_ALL]
    THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CLOSURE_WRITE_NZCV;closure_cond_flags;LET_DEF;LET_END_DEF;CLOSURE_FLAGS_PACKED] THEN
    MESON_TAC[]);;
let CLOSURE_CCMP_ACTION = closure_cond_actions arm_CCMP true;;
let CLOSURE_CCMN_ACTION = closure_cond_actions arm_CCMN false;;

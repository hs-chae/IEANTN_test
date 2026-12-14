(* One immutable CBZ Xk,+4 image. Both destinations have address 4*(k+1). *)
let round5_memory = new_definition
 `round5_memory (a:int64) : byte = if val a MOD 4 = 0 then word(32 + (val a DIV 4) MOD 32)
    else if val a MOD 4 = 3 then word 180 else word 0`;;
let round5_cpu = new_definition
 `round5_cpu (v:31 word) (k:num) e = armstate_RECORD (word(4*k))
    (\i:5 word. if bit (val i) v then word 0 else word 1) (\i. word 0)
    (word 0) round5_memory e`;;
let round5_history = new_recursive_definition num_RECURSION
 `(round5_history 0 (v:31 word) e = e) /\
  (round5_history (SUC n) v e =
    CONS (EventJump(word(4*n):int64,word(4*(n+1)),bit n v)) (round5_history n v e))`;;

let r5_num = TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV);;
let r5_leaf k =
  let raw = 0xb4000020+k in
  let sc = Printf.sprintf "round5_cpu v %d e" k in
  let s = parse_term sc in
  let f = MATCH_MP ISA_FETCH_SOME (isa_decode raw) in
  let goal = Printf.sprintf
    "!v e t. arm (%s) t <=> t = round5_cpu v %d (CONS (EventJump(word %d,word %d,bit %d v)) e)"
    sc (k+1) (4*k) (4*(k+1)) k in
  let bytes = closure_fetch_bytes raw in
  let image = prove(fst(dest_imp(concl(SPECL [s;`t:armstate`] f))),
    REWRITE_TAC[bytes;round5_cpu;round5_memory;armstate_COMPONENTS] THEN
    CONV_TAC r5_num THEN REWRITE_TAC[divides] THEN EXISTS_TAC (mk_small_numeral k) THEN CONV_TAC NUM_REDUCE_CONV) in
  let form = MATCH_MP (SPECL [s;`t:armstate`] f) image in
  let form = REWRITE_RULE[arm_CBZ;LET_DEF;LET_END_DEF;SEQ;assign;WRITE_ENTIRETY] form in
  let form = CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) form in
  let form = REWRITE_RULE[WORD_RULE `word_sub (word_add x y) y = x`] form in
  let form = CONV_RULE r5_num form in
  let component = List.nth [X0;X1;X2;X3;X4;X5;X6;X7;X8;X9;X10;X11;X12;X13;X14;X15;
                            X16;X17;X18;X19;X20;X21;X22;X23;X24;X25;X26;X27;X28;X29;X30] k in
  let post = rhs(rhs(snd(strip_forall(parse_term goal)))) in
  let l,r = dest_eq(rhs(concl form)) in
  let state = if aconv l `t:armstate` then r else l in
  let eq = prove(mk_eq(state,post),ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
    REWRITE_TAC[round5_cpu;armstate_COMPONENTS;component;XREG;READ_COMPONENT_COMPOSE;READ_ELEMENT;ARITH] THEN
    CONV_TAC r5_num THEN ASM_CASES_TAC (parse_term(Printf.sprintf "bit %d (v:31 word)" k)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC r5_num THEN REWRITE_TAC[]) in
  prove(parse_term goal,REPEAT GEN_TAC THEN MESON_TAC[form;eq]);;

let ROUND5_FIRST = r5_leaf 0;;

let ROUND5_LEAVES = ROUND5_FIRST :: List.init 30 (fun i -> r5_leaf (i+1));;

let ROUND5_ZERO = prove
 (`!v e t. steps arm 0 (round5_cpu v 0 e) t <=> t = round5_cpu v 0 (round5_history 0 v e)`,
  REWRITE_TAC[STEPS_TRIVIAL;round5_history] THEN MESON_TAC[]);;

let r5_extend k previous leaf =
  let n = mk_small_numeral k in
  let joined = CONV_RULE r5_num (ISPECL [`arm`;n;`1`;`round5_cpu v 0 e`;`t:armstate`] STEPS_ADD) in
  let history = CONV_RULE r5_num (INST [n,`n:num`] (CONJUNCT2 round5_history)) in
  let goal = parse_term(Printf.sprintf
    "!v e t. steps arm %d (round5_cpu v 0 e) t <=> t=round5_cpu v %d (round5_history %d v e)"
    (k+1) (k+1) (k+1)) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[joined;STEPS_ONE;previous;history] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[leaf]);;

let ROUND5_31 = List.fold_left2 (fun prev k leaf -> r5_extend k prev leaf)
  ROUND5_ZERO (List.init 31 (fun k -> k)) ROUND5_LEAVES;;

let ROUND5_HISTORY_BITS = prove
 (`!n. !v w:31 word. !e f. round5_history n v e = round5_history n w f ==>
      !j. j<n ==> (bit j v <=> bit j w)`,
  INDUCT_TAC THEN REWRITE_TAC[round5_history;CONS_11;injectivity "address_uarch_event";PAIR_EQ;LT] THEN
  ASM_MESON_TAC[]);;

let ROUND5_INJECTIVE = prove
 (`!v w:31 word. !e f. round5_history 31 v e = round5_history 31 w f ==> v=w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN ASM_MESON_TAC[ROUND5_HISTORY_BITS]);;

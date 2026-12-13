(* Symbolic action characteristics. The right hand sides describe the entire
   successor relation, including the unconstrained successor on a failed guard. *)
let closure_mem_rule action typ field data ev =
  let goal = parse_term (Printf.sprintf
    "!rt:(armstate,%s word)component. !rn off s t. %s rt rn off s t <=>\n\
     let base = read rn s in\n\
     let addr = word_add base (offset_address off s) in\n\
     let wb = offset_writesback off in\n\
     if (rn = SP ==> aligned 16 base) /\\ (wb ==> orthogonal_components rt rn)\n\
     then let first = write (%s) (%s) s in\n\
          let noted = write events (CONS (%s (addr,dimindex (:%s) DIV 8)) (read events s)) first in\n\
          (if wb then write rn (word_add base (offset_writeback off s)) noted else noted) = t\n\
     else T" typ action field data ev typ) in
  prove(goal, REPEAT GEN_TAC THEN REWRITE_TAC[arm_LDR;arm_STR;LET_DEF;LET_END_DEF] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SEQ;assign;ASSIGNS_THM;WRITE_ENTIRETY;EXISTS_REFL] THEN ASM_MESON_TAC[]);;
let CLOSURE_LDR_ALL = closure_mem_rule "arm_LDR" "N" "rt" "read (memory :> wbytes addr) s" "EventLoad";;
let CLOSURE_STR_ALL = closure_mem_rule "arm_STR" "N" "memory :> wbytes addr" "read rt s" "EventStore";;

let CLOSURE_STORE_BYTE = prove
 (`!s a b (v:int64).
   read memory (write (memory :> bytes64 a) v s) b =
   (if val(word_sub b a) < 8 then word(limb 8 (val v) (val(word_sub b a)))
    else read memory s b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes64; WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[WRITE_BYTES;asword;through;write]);;

let CLOSURE_READ_VALUE = prove
 (`!s (a:int64). val(read (memory :> wbytes a) s:int64) =
     nsum {i | i < 8} (\i. 2 EXP (8 * i) * val(read memory s (word_add a (word i))))`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_WBYTES; DIMINDEX_64; READ_BYTES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CLOSURE_DECODED_STEP = prove
 (`!s t i. arm_decode s (read PC s) i ==>
    (arm s t <=> arm_execute i (write PC (word_add (read PC s) (word 4)) s) t)`,
  REWRITE_TAC[arm; SEQ] THEN MESON_TAC[arm_decode_unique]);;

(* The actual PrimeCover STR at 0x400088 and its paired LDR encoding. *)
let CLOSURE_SITE_STR_RAW = DECODE_CONV `decode (word 0xf820788b)`;;
let CLOSURE_SITE_LDR_RAW = DECODE_CONV `decode (word 0xf860788b)`;;
let closure_fixed_mem th =
  let out = MATCH_MP ISA_FETCH_SOME th in
  let out = REWRITE_RULE[CLOSURE_STR_ALL;CLOSURE_LDR_ALL;LET_DEF;LET_END_DEF;
    offset_address;offset_writeback;offset_writesback; XREG_NE_SP;DIMINDEX_64] out in
  CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out;;
let CLOSURE_SITE_STR_FULL = closure_fixed_mem CLOSURE_SITE_STR_RAW;;
let CLOSURE_SITE_LDR_FULL = closure_fixed_mem CLOSURE_SITE_LDR_RAW;;
let CLOSURE_SITE_STR_BYTES = closure_fetch_bytes 0xf820788b;;
let CLOSURE_SITE_LDR_BYTES = closure_fetch_bytes 0xf860788b;;

let CLOSURE_BYTES64_EQ = prove
 (`!a:int64. (wbytes a:((int64->byte),int64)component) = bytes64 a`,
  REWRITE_TAC[wbytes;bytes64;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let closure_site_fields load full =
  let n = if load then "4167071883" else "4162877579" in
  let mem = if load then "read memory t = read memory s /\\ read registers t = write (element(word 11)) v (read registers s) /\\"
            else "read registers t = read registers s /\\ v = read X11 s /\\" in
  let stmt = Printf.sprintf
    "!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word %s:int32))) ==>
    (arm s t <=> ?a pc v.
      closure_word64_sum (read X4 s) (word_shl (read X0 s) 3) a /\\
      closure_word64_sum (read PC s) (word 4) pc /\\ read PC t = pc /\\
      read simdregisters t = read simdregisters s /\\ read flags t = read flags s /\\
      read events t = CONS (%s (a,8)) (read events s) /\\ %s
      closure_bus (\\i:3 word. word_add a (word_zx i))
                  (\\i:3 word. word(limb 8 (val v) (val i)):byte)
                  (read memory s) (read memory %s))" n
        (if load then "EventLoad" else "EventStore") mem (if load then "s" else "t") in
  let simp = if load then CLOSURE_LOAD64_BUS else CLOSURE_STORE64_BUS in
  prove(parse_term stmt, REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[full;CLOSURE_SUM_TOTAL] THEN
    REWRITE_TAC[simp;CLOSURE_BYTES64_EQ] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[X11;XREG;ARITH;WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;WORD_VAL] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;
let CLOSURE_SITE_STR_GRAPH = closure_site_fields false CLOSURE_SITE_STR_FULL;;
let CLOSURE_SITE_LDR_GRAPH = closure_site_fields true CLOSURE_SITE_LDR_FULL;;

(* Shared quantification and wiring of every address, PC, data and total memory
   successor. The architecture record constructor is independently onto. *)
let closure_move_at = new_definition
 `closure_move_at (address:A->bool) (pc:A->bool) (transfer:A->A->B->bool)
     (assemble:A->A->A->B->C) (t:C) a p v m <=>
    address a /\ pc p /\ transfer a v m /\ t = assemble a p v m`;;

let closure_site_certificate load fields =
  let num = if load then 4167071883 else 4162877579 in
  let regs = if load then "write (element(word 11)) v (read registers s)" else "read registers s" in
  let control = if load then "m = read memory s" else "v = read X11 s" in
  let post = if load then "read memory s" else "m" in
  let stmt = Printf.sprintf
    "!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word %d:int32))) ==>
      (arm s t <=> ?a p v m. closure_move_at (closure_word64_sum (read X4 s) (word_shl (read X0 s) 3))
       (closure_word64_sum (read PC s) (word 4))
       (\\a v m. closure_bus (\\i:3 word. word_add a (word_zx i))
            (\\i:3 word. word(limb 8 (val v) (val i)):byte) (read memory s) (%s) /\\ %s)
       (\\a p v m. armstate_RECORD p (%s) (read simdregisters s) (read flags s) m
           (CONS (%s (a,8)) (read events s))) t a p v m)" num post control regs
       (if load then "EventLoad" else "EventStore") in
  prove(parse_term stmt, REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[fields; closure_move_at] THEN
    ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN REWRITE_TAC[armstate_COMPONENTS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN MESON_TAC[]);;
let CLOSURE_SITE_STR_CERTIFICATE = closure_site_certificate false CLOSURE_SITE_STR_GRAPH;;
let CLOSURE_SITE_LDR_CERTIFICATE = closure_site_certificate true CLOSURE_SITE_LDR_GRAPH;;

let CLOSURE_SCALE3 = prove
 (`!i:int64. val(word_shl i 3) = (val i * 8) MOD 18446744073709551616`,
  REWRITE_TAC[VAL_WORD_SHL;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_AC]);;

(* Eliminate the raw fetch premise: the four bytes suffice to distinguish
   the live relational case from the misaligned, empty successor set. *)
let closure_memory_total cert bytes =
  let v= `s:armstate` and t= `t:armstate` in
  let ct = SPECL [v;t] cert and bt = SPECL [v;`read PC s`] bytes in
  let guard = rhs (concl bt) in
  let aligned,data = dest_conj guard in
  let original,g = dest_eq(snd(dest_imp(concl ct))) in
  let goal = list_mk_forall([v;t],mk_imp(data,mk_eq(original,mk_conj(aligned,g)))) in
  prove(goal, REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC aligned THEN ASM_REWRITE_TAC[] THENL
    [MP_TAC ct THEN ASM_REWRITE_TAC[bt]; ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED]]);;
let CLOSURE_SITE_STR_TOTAL = closure_memory_total CLOSURE_SITE_STR_CERTIFICATE CLOSURE_SITE_STR_BYTES;;
let CLOSURE_SITE_LDR_TOTAL = closure_memory_total CLOSURE_SITE_LDR_CERTIFICATE CLOSURE_SITE_LDR_BYTES;;

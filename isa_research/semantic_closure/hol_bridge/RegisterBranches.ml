(* Native proofs on the complete pair of opcode bits and the five register bits. *)
let closure_ret = isa_raw_branch "RET" 0xd65f0000 `rn:5 word`
  "word (0xd65f0000 + val (rn:5 word) * 2 EXP 5):int32" [`rn:5 word`,`Rn:5 word`]
  "SOME (arm_RET (XREG' (rn:5 word)))";;
let CLOSURE_RET_RAW = GEN_ALL(assoc "ISA_RAW_RET" closure_ret);;
let CLOSURE_RET_FULL = GEN_ALL(assoc "ISA_FETCHED_RET" closure_ret);;

let CLOSURE_RET_OUTCOME = prove
 (`!rn:5 word. !s. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(0xd65f0000 + val rn * 2 EXP 5):int32))) ==>
     (?t. arm s t) /\
     (!t. arm s t ==>
       read PC t = read (XREG' rn) s /\
       read events t = CONS (EventJump (read PC s,read (XREG' rn) s,T)) (read events s) /\
       read X30 t = read X30 s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[CLOSURE_RET_FULL;LET_DEF;LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[] THEN MESON_TAC[]);;

let CLOSURE_REG_UNSUPPORTED = prove
 (`!op:2 word. !rn:5 word. ~(op = word 2) ==>
    decode(word(3592355840 + val op * 2097152 + val rn * 32)) = NONE`,
  REWRITE_TAC[FORALL_VAL_GEN] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV (NUM_RED_CONV ORELSEC WORD_NUM_RED_CONV)) THEN
  PURE_REWRITE_TAC(List.concat(List.map (fun op ->
      List.init 32 (fun n -> isa_decode (0xd61f0000 + (op lsl 21) + 32*n))) [0;1;3])) THEN
  REWRITE_TAC[]);;

let CLOSURE_REG_NO_STEP = prove
 (`!op:2 word. !rn:5 word. ~(op = word 2) ==>
   !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(3592355840 + val op * 2097152 + val rn * 32):int32)))
   ==> ~arm s t`,
  MESON_TAC[CLOSURE_REG_UNSUPPORTED; ISA_FETCH_NONE]);;

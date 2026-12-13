(* Original six-field ARM record. Every tuple is a real state, and the
   observations determine the entire state including the event prefix. *)
let CLOSURE_ARM_IMAGE = prove
 (`(!pc r q f m e. ?s. read PC s = pc /\ read registers s = r /\
      read simdregisters s = q /\ read flags s = f /\ read memory s = m /\
      read events s = e) /\
   (!s. armstate_RECORD (read PC s) (read registers s) (read simdregisters s)
         (read flags s) (read memory s) (read events s) = s)`,
  CONJ_TAC THENL [
    REPEAT GEN_TAC THEN EXISTS_TAC `armstate_RECORD pc r q f m e` THEN REWRITE_TAC[armstate_COMPONENTS];
    MATCH_MP_TAC armstate_INDUCT THEN REWRITE_TAC[armstate_COMPONENTS]]);;

let CLOSURE_ARM_EQUAL = prove
 (`!s t. s = t <=> read PC s = read PC t /\ read registers s = read registers t /\
      read simdregisters s = read simdregisters t /\ read flags s = read flags t /\
      read memory s = read memory t /\ read events s = read events t`,
  MESON_TAC[CONJUNCT2 CLOSURE_ARM_IMAGE]);;

let CLOSURE_HINT_FIELDS = prove
 (`!f:7 word. !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3573751839 + 32 * val f):int32))) ==>
    (arm s t <=> (f = word 0 \/ f = word 34) /\
      read PC t = word_add (read PC s) (word 4) /\
      read registers t = read registers s /\ read simdregisters t = read simdregisters s /\
      read flags t = read flags s /\ read memory t = read memory s /\ read events t = read events s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[CLOSURE_HINT_STEP] THEN
  ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;

let CLOSURE_ARM_READS = prove
 (`(!s n. read (XREG' n) s = if val n < 31 then read registers s n else word 0) /\
    (!s. read SP s = read registers s (word 31)) /\
    (!s n. read (QREG' n) s = read simdregisters s n) /\
    (!s. (read NF s <=> bit 3 (read flags s)) /\ (read ZF s <=> bit 2 (read flags s)) /\
         (read CF s <=> bit 1 (read flags s)) /\ (read VF s <=> bit 0 (read flags s)))`,
  REWRITE_TAC[XREG';XREG;SP;QREG';QREG;NF;ZF;CF;VF;XZR;READ_RVALUE;READ_COMPONENT_COMPOSE;
              READ_ELEMENT;READ_BITELEMENT;WORD_VAL; GE; GSYM NOT_LT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[READ_ELEMENT;READ_COMPONENT_COMPOSE;READ_RVALUE;WORD_VAL]);;

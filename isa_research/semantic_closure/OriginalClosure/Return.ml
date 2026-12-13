(* The complete native RET relation for every source register and every
   alignment, including the jump history in the otherwise unchanged frame. *)
let ISA_RET_FRAME = prove
 (`!r:5 word. !s t.
    bytes_loaded s (read PC s)
      (bytelist_of_num 4 (val(word(0xd65f0000 + val r * 2 EXP 5):int32)))
    ==> (arm s t <=> 4 divides val(read PC s) /\
      closure_frame (read PC t) (read (XREG' r) s)
        (write PC (word 0) t)
        (write events (CONS (EventJump (read PC s,read (XREG' r) s,T)) (read events s))
          (write PC (word 0) s)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `4 divides val(read PC s)` THENL
   [MP_TAC(SPECL [`r:5 word`;`s:armstate`;`t:armstate`] CLOSURE_RET_FULL) THEN
    ASM_REWRITE_TAC[aligned_bytes_loaded;closure_frame] THEN
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [CLOSURE_ARM_EQUAL] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CLOSURE_ARM_EQUAL] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
    MESON_TAC[];
    ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED]]);;

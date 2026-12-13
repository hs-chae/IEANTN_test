let CLOSURE_REG_ABSENT = prove
 (`!op:2 word. !rn:5 word. !s t.
    ~(op = word 2) /\ bytes_loaded s (read PC s)
      (bytelist_of_num 4 (val(word(3592355840 + val op * 2097152 + val rn * 32):int32)))
    ==> ~arm s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `4 divides val(read PC s)` THENL
   [MP_TAC(SPECL [`op:2 word`;`rn:5 word`] CLOSURE_REG_NO_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`s:armstate`;`t:armstate`]) THEN
    ASM_REWRITE_TAC[aligned_bytes_loaded];
    ASM_MESON_TAC[ISA_MISALIGNED_PC_STUCK]]);;

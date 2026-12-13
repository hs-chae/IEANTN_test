(* Original HOL has no successors for these raw words, even at an unaligned
   fetch PC. The antecedent only places the instruction bytes in memory. *)
let CLOSURE_HINT_OUTSIDE_ALL = prove
 (`!f:7 word. !s t.
    ~(f = word 0) /\ ~(f = word 34) /\
    bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3573751839 + 32 * val f):int32)))
    ==> ~arm s t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `4 divides val(read PC s)`
  THENL [MP_TAC(SPECL [`f:7 word`;`s:armstate`;`t:armstate`] CLOSURE_HINT_STEP)
         THEN ASM_REWRITE_TAC[aligned_bytes_loaded];
         ASM_MESON_TAC[ISA_MISALIGNED_PC_STUCK]]);;

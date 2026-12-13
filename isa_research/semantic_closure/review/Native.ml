(* A failed SP guard admits both the unchanged PC and every chosen replacement.
   This is a theorem about the original arm_STR, before pipeline increment. *)
let REVIEW_UNALIGNED_PC = prove
 (`!rt:(armstate,64 word)component. !off s (p:int64).
     ~(aligned 16 (read SP s)) ==>
     arm_STR rt SP off s s /\ arm_STR rt SP off s (write PC p s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[CLOSURE_STR_ALL; LET_DEF; LET_END_DEF]);;

let REVIEW_UNALIGNED_PC_RANGE = prove
 (`!rt:(armstate,64 word)component. !off s (p:int64).
     ~(aligned 16 (read SP s)) ==>
     ?t. arm_STR rt SP off s t /\ read PC t = p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `write PC p s` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CLOSURE_STR_ALL; LET_DEF; LET_END_DEF];
    CONV_TAC (LAND_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC]);;

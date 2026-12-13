(* This conservative HOL definition supplies an equality-only observable
   characterization, with no HOL conditional, choice, or component parameter. *)
let closure_cell = new_definition
 `closure_cell (a:A) (v:B) (m:A->B) n <=>
   n a = v /\ (!q. ~(q = a) ==> n q = m q)`;;

let CLOSURE_ELEMENT_IFF = prove
 (`!a:A. !v:B. !m n. write (element a) v m = n <=> closure_cell a v m n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closure_cell;FUN_EQ_THM;element;write] THEN
  EQ_TAC THENL [DISCH_TAC THEN CONJ_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN REWRITE_TAC[] THEN MESON_TAC[];
     REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    STRIP_TAC THEN X_GEN_TAC `q:A` THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

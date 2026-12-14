(* An encoded 31 denotes XZR/WZR for Rt, but SP for Rn. On every
   non-31 alias the original writeback orthogonality check fails. *)
let CLOSURE_WB_DISTINCT = prove
 (`!d n:5 word. ~(d=n) ==> orthogonal_components (XREG_SP d) (XREG_SP n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[XREG_SP] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN CONJ_TAC THENL
    [CONV_TAC VALID_COMPONENT_CONV;ASM_SIMP_TAC[ORTHOGONAL_COMPONENTS_ELEMENT]]);;

let closure_wb_same wide =
  let base = `XREG_SP (d:5 word)` in
  let rt = if wide then base else `XREG_SP (d:5 word) :> zerotop_32` in
  let name = if wide then "int64" else "int32" in
  let goal=mk_forall(`d:5 word`,mk_neg(mk_icomb(mk_icomb(`orthogonal_components`,rt),base))) in
  prove(goal,GEN_TAC THEN REWRITE_TAC[orthogonal_components] THEN DISCH_THEN(fun h ->
    let z=el 1 (CONJUNCTS h) in
    MP_TAC (SPECL [parse_term ("word 0:"^name);`s:armstate`] z) THEN
    MP_TAC (SPECL [parse_term ("word 1:"^name);`s:armstate`] z)) THEN
    REWRITE_TAC[WRITE_ZEROTOP_32;XREG_SP] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV) THEN
    MESON_TAC[WORD_ARITH `~(word 0:int64=word 1)`]);;
let CLOSURE_WB_XSAME=closure_wb_same true;;
let CLOSURE_WB_WSAME=closure_wb_same false;;

let closure_wb_orth wide =
  let text = Printf.sprintf "!d n:5 word. orthogonal_components (%s d) (XREG_SP n) <=> (d=n ==> d=word 31)"
    (if wide then "XREG'" else "WREG'") in
  prove(parse_term text, REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_WREG_X;CLOSURE_XREG_FIELD] THEN
    ASM_CASES_TAC `d:5 word=word 31` THEN ASM_REWRITE_TAC[XZR;ORTHOGONAL_COMPONENTS_RVALUE] THEN
    ASM_CASES_TAC `n:5 word=d` THEN ASM_REWRITE_TAC[GSYM XREG_SP;CLOSURE_WB_XSAME;CLOSURE_WB_WSAME] THEN
    ASM_MESON_TAC[CLOSURE_WB_DISTINCT;ORTHOGONAL_COMPONENTS_SUB_LEFT]);;
let CLOSURE_WB_XORTH=closure_wb_orth true;;
let CLOSURE_WB_WORTH=prove
 (`!d n:5 word. orthogonal_components (WREG' d) (XREG_SP n) <=> (d=n ==> d=word 31)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN DISCH_THEN(fun h -> RULE_ASSUM_TAC (SUBS [SYM h])) THEN
    ASM_CASES_TAC `d:5 word=word 31` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `orthogonal_components (WREG' d) (XREG_SP d)` THEN
    ASM_REWRITE_TAC[CLOSURE_WREG_X;CLOSURE_XREG_FIELD;GSYM XREG_SP;CLOSURE_WB_WSAME];
    DISCH_TAC THEN REWRITE_TAC[CLOSURE_WREG_X] THEN MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
    ASM_REWRITE_TAC[CLOSURE_WB_XORTH]]);;

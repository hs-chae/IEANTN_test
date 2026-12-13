let CLOSURE_NOP_DECODE = DECODE_CONV `decode (word 0xd503201f)`;;
let CLOSURE_BTI_DECODE = DECODE_CONV `decode (word 0xd503245f)`;;

let closure_hint_step raw action def rawth =
  let goal = parse_term(Printf.sprintf
      "!s t. aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word %s:int32))) ==>
       (arm s t <=> write PC (word_add (read PC s) (word 4)) s = t)" raw) in
  prove(goal, REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (parse_term("arm_decode s (read PC s) " ^ action)) MP_TAC THENL
      [REWRITE_TAC[arm_decode] THEN EXISTS_TAC (parse_term("word " ^ raw ^ ":int32"))
       THEN ASM_REWRITE_TAC[rawth];
       DISCH_THEN(MP_TAC o MATCH_MP (SPEC_ALL CLOSURE_DECODED_STEP)) THEN
       REWRITE_TAC[arm_execute;def]]);;
let CLOSURE_NOP_RAW_STEP = closure_hint_step "0xd503201f" "arm_NOP" arm_NOP CLOSURE_NOP_DECODE;;
let CLOSURE_BTI_RAW_STEP = closure_hint_step "0xd503245f" "arm_BTI" arm_BTI CLOSURE_BTI_DECODE;;

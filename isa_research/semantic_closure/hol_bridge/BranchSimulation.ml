(* The old PC and the complete native memory frame have their own checked
   ports. The event carries both the pre-step PC and the resolved target. *)
let closure_branch_cert link full =
  let base = if link then 2483027968 else 335544320 in
  let regs = if link then "write (element(word 30)) p (read registers s)" else "read registers s" in
  let statement = Printf.sprintf
   "!f:26 word. !s t. aligned_bytes_loaded s (read PC s)
     (bytelist_of_num 4 (val(word(%d + val f):int32))) ==>
    (arm s t <=> ?a p v z. closure_move_at
       (closure_word64_sum (read PC s) (word_sx (word(val f * 4):28 word)))
       (closure_word64_sum (read PC s) (word 4))
       (\\a v z. v=read PC s /\\ z=read memory s)
       (\\a p v z. armstate_RECORD a (%s) (read simdregisters s) (read flags s) z
          (CONS (EventJump(v,a,T)) (read events s))) t a p v z)" base regs in
  prove(parse_term statement, REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[full] THEN
    REWRITE_TAC[closure_move_at;CLOSURE_SUM_TOTAL] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;X30;XREG;ARITH;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;
let CLOSURE_B_CERT = closure_branch_cert false CLOSURE_B_FULL;;
let CLOSURE_BL_CERT = closure_branch_cert true CLOSURE_BL_FULL;;
let CLOSURE_B_TOTAL = closure_fetched_total [`f:26 word`] CLOSURE_B_CERT;;
let CLOSURE_BL_TOTAL = closure_fetched_total [`f:26 word`] CLOSURE_BL_CERT;;

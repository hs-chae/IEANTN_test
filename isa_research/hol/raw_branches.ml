let ISA_XREG_READ_PC = prove
 (`!rn v s. read (XREG' rn) (write PC v s) = read (XREG' rn) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[XREG';XREG] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[XZR; READ_RVALUE; READ_COMPONENT_COMPOSE] THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC);;

let isa_raw_branch name base wordfield raw arg_inst action =
  let code = parse_term raw in
  let leaf = hd (snd (snd (get_dt
    (Array.init 32 (fun k -> Some (base land (1 lsl k) <> 0))) (Lazy.force isa_add_pos)))) in
  let th = TRANS (SPEC code decode) (INST ((code,isa_var)::arg_inst) leaf) in
  let th = REWRITE_RULE[] th in
  if not (aconv (rhs (concl th)) (parse_term action)) then failwith (isa_text th);
  let d = prove(concl th, MATCH_MP_TAC (DISCH_ALL th) THEN
    SPEC_TAC(wordfield,wordfield) THEN
    REWRITE_TAC[FORALL_VAL_GEN; VAL_WORD; CONSPAT_pat_set; NILPAT_pat_set; word1; bitval] THEN
    CONV_TAC (DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  let f = MATCH_MP ISA_FETCH_SOME d in
  let op = REWRITE_RULE [ISA_B_TARGET;ISA_BL_TARGET;ISA_RET_TARGET;LET_DEF;LET_END_DEF] f in
  let op = CONV_RULE (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
                     TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) op in
  let op = REWRITE_RULE[ISA_XREG_READ_PC;WORD_RULE `word_sub (word_add p a) a :int64 = p`] op in
  ["ISA_RAW_" ^ name,d; "ISA_FETCHED_" ^ name,op];;

let isa_raw_branches out =
  let oc = open_out out in
  let rows = List.concat [
    isa_raw_branch "B" 0x14000000 `imm26:26 word`
      "word (335544320 + val (imm26:26 word)):int32" [`F`,`op:bool`]
      "SOME (arm_B (word (val (imm26:26 word) * 4)))";
    isa_raw_branch "BL" 0x94000000 `imm26:26 word`
      "word (2483027968 + val (imm26:26 word)):int32" [`T`,`op:bool`]
      "SOME (arm_BL (word (val (imm26:26 word) * 4)))";
    isa_raw_branch "RET" 0xd65f0000 `rn:5 word`
      "word (0xd65f0000 + val (rn:5 word) * 2 EXP 5):int32" [`rn:5 word`,`Rn:5 word`]
      "SOME (arm_RET (XREG' (rn:5 word)))"] in
  List.iter (isa_closed_row oc) rows; close_out oc;;

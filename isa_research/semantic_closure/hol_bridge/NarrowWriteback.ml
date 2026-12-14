(* Original byte/halfword pre/post indexing. Independent Rn/Rt fields retain
   the original nondeterminism for a non-SP alias on both loads and stores. *)
let closure_nwb_raw pre half signed control =
  let _,opcode,_,narrow_reg = closure_narrow_info half signed control in
  let base = (if half then 0x78000000 else 0x38000000) + (if signed then 0x800000 else 0) +
    (if control then 0x400000 else 0) + (if pre then 0xc00 else 0x400) in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(i:9 word) * 4096 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let bit = if control then `T` else `F` in
  let field = if signed then `w:bool` else `ld:bool` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldstb;arm_ldsth;arm_ldrsb;arm_ldrsh] (INST
    [bit,field;`i:9 word`,`imm9:9 word`;`n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (%s (word_sx(i:9 word))))"
    opcode (if narrow_reg then "WREG'" else "XREG'") (if pre then "Preimmediate_Offset" else "Postimmediate_Offset")) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_wb_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_wb_vars th;;

let closure_nwb_total pre half signed control =
  let raw = closure_nwb_raw pre half signed control in
  let action = closure_narrow_action half signed control in
  let out = MATCH_MP ISA_FETCH_SOME (SPECL closure_wb_vars raw) in
  let out = REWRITE_RULE[action;LET_DEF;LET_END_DEF;offset_address;offset_writeback;offset_writesback;
    CLOSURE_WB_XORTH;CLOSURE_WB_WORTH;CLOSURE_XREG_SP_EQ;CLOSURE_READ_REG_WPC;
    CLOSURE_WREG_X;READ_ZEROTOP_32;WRITE_ZEROTOP_32;ISA_XREG_READ_PC;CLOSURE_ALIGN16_COORD;
    CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_RD_WRITE_REGS;WORD_ADD_0;XREG_SP] out in
  let out = CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out in
  let cert = REWRITE_RULE[WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;
    CLOSURE_NARROW_RECORD_WRITES;armstate_COMPONENTS] out in
  closure_fetched_total closure_wb_vars (GENL closure_wb_vars cert);;

let closure_nwb_roots = List.concat_map (fun pre -> List.concat_map (fun half ->
  List.concat_map (fun signed -> List.map (fun control ->
    (if pre then "pre" else "post")^(if half then "H" else "B")^
    (if signed then (if control then "signedW" else "signedX") else (if control then "load" else "store")),
    closure_nwb_total pre half signed control) [false;true]) [false;true]) [false;true]) [false;true];;

(* All twelve native narrow register-offset leaves. The size, operation, and
   shift are frozen root selectors; the three physical GPR indices stay free. *)
let closure_nr_vars = [`n:5 word`;`m:5 word`;`d:5 word`];;

let closure_nr_raw half signed control opt scaled =
  let _,opcode,_,narrow_reg = closure_narrow_info half signed control in
  let base = (if half then 0x78200800 else 0x38200800) + (if signed then 0x800000 else 0) +
    (if control then 0x400000 else 0) + opt * 8192 + (if scaled then 4096 else 0) in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(m:5 word) * 65536 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let bit b = if b then `T` else `F` in
  let fld = if signed then `w:bool` else `ld:bool` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldstb;arm_ldsth;arm_ldrsb;arm_ldrsh] (INST
    [bit control,fld;bit scaled,`S:bool`;`m:5 word`,`Rm:5 word`;`n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let index = if opt=3 then "XREG' m" else "Extendedreg (WREG' m) "^(if opt=2 then "UXTW" else "SXTW") in
  let offset = if half && scaled then "Shiftreg_Offset ("^index^") 1" else "Register_Offset ("^index^")" in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (%s))"
    opcode (if narrow_reg then "WREG'" else "XREG'") offset) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_nr_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_nr_vars th;;

let closure_nr_total half signed control opt scaled =
  let raw = closure_nr_raw half signed control opt scaled in
  let action = closure_narrow_action half signed control in
  let out = MATCH_MP ISA_FETCH_SOME (SPECL closure_nr_vars raw) in
  let out = REWRITE_RULE[action;LET_DEF;LET_END_DEF;offset_address;offset_writeback;offset_writesback;
    Extendedreg_DEF;read;extendreg_operation;WORD_ZX_TRIVIAL;
    CLOSURE_XREG_SP_EQ;CLOSURE_READ_REG_WPC;CLOSURE_WREG_X;READ_ZEROTOP_32;WRITE_ZEROTOP_32;
    ISA_XREG_READ_PC;CLOSURE_ALIGN16_COORD;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_RD_WRITE_REGS] out in
  let out = CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out in
  let cert = REWRITE_RULE[WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;
    CLOSURE_NARROW_RECORD_WRITES;armstate_COMPONENTS] out in
  closure_fetched_total closure_nr_vars (GENL closure_nr_vars cert);;

let closure_nr_roots = List.concat_map (fun half -> List.concat_map (fun signed ->
  List.concat_map (fun control -> List.concat_map (fun opt -> List.filter_map (fun scaled ->
    if not half && not signed && opt=3 && scaled then None else
    let name = "r"^(if half then "H" else "B")^(if signed then (if control then "signedW" else "signedX")
      else (if control then "load" else "store"))^(if opt=3 then "X" else if opt=2 then "UXTW" else "SXTW")^
      (if scaled then "S1" else "S0") in
    Some(name,closure_nr_total half signed control opt scaled)) [false;true]) [2;3;6])
      [false;true]) [false;true]) [false;true];;

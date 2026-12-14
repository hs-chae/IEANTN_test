(* STUR/LDUR, size and operation are independent of imm9, Rn and Rt. *)
let closure_unscaled_base big h sg b =
  (if big then (if h then 0xf8000000 else 0xb8000000) else (if h then 0x78000000 else 0x38000000)) +
  (if sg then 0x800000 else 0) + (if b then 0x400000 else 0);;

let closure_unscaled_raw big half signed control =
  let _,short_op,_,short_reg = closure_narrow_info half signed control in
  let opcode = if big then (if control then "LDR" else "STR") else short_op in
  let narrow_reg = if big then not half else short_reg in
  let base = closure_unscaled_base big half signed control in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(i:9 word) * 4096 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let bit = if control then `T` else `F` in
  let field = if signed then `w:bool` else `is_ld:bool` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldst;arm_ldstb;arm_ldsth;arm_ldrsb;arm_ldrsh] (INST
    [(if half then `T` else `F`),`x:bool`;bit,field;`i:9 word`,`imm9:9 word`;`n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (Immediate_Offset (word_sx(i:9 word))))"
    opcode (if narrow_reg then "WREG'" else "XREG'")) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_wb_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_wb_vars th;;

let closure_unscaled_narrow half signed control =
  let raw = closure_unscaled_raw false half signed control in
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

let closure_unscaled_wide wide load =
  let full = closure_wb_full wide (closure_unscaled_raw true wide false load) in
  let bytes = if wide then 8 else 4 in
  let base = closure_unscaled_base true wide false load in
  let rd = "(if d:5 word=word 31 then word 0 else read registers s d)" in
  let regs = if load then "(if d = word 31 then read registers s else write (element d) v (read registers s))"
             else "read registers s" in
  let value = if wide then "v" else "(word_zx v:int32)" in
  let constraint_ = if load then "z = read memory s"
                    else value ^ " = " ^ (if wide then rd else "word_zx "^rd) in
  let output = if load then "read memory s" else "z" in
  let guard = "(n:5 word = word 31 ==> val(read registers s n) MOD 16 = 0)" in
  let statement = Printf.sprintf
   "!n:5 word. !i:9 word. !d:5 word. !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%d + val i*4096 + val n*32 + val d):int32))) ==>
     (arm s t <=>
       if %s then ?a p (result:%s) z.
       closure_move_at (closure_word64_sum (read registers s n) (word_sx (i:9 word)))
           (closure_word64_sum (read PC s) (word 4))
           (\\a v z. closure_bus (\\j:%d word. word_add a (word_zx j))
              (\\j:%d word. word(limb 8 (val %s) (val j)):byte) (read memory s) (%s) /\\ %s)
           (\\a p v z. armstate_RECORD p (%s) (read simdregisters s) (read flags s) z
             (CONS (%s (a,%d)) (read events s))) t a p %s z else T)"
       base guard (if wide then "int64" else "int32") (if wide then 3 else 2) (if wide then 3 else 2)
       value output constraint_ regs (if load then "EventLoad" else "EventStore") bytes
       (if wide then "result" else "(word_zx result)") in
  let bus = if wide then (if load then CLOSURE_LOAD64_BUS else CLOSURE_STORE64_BUS)
            else (if load then CLOSURE_LOAD32_BUS else CLOSURE_STORE32_BUS) in
  let cert = prove(parse_term statement, REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[full;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_ALIGN16_COORD] THEN
    ASM_CASES_TAC (parse_term guard) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[closure_move_at;CLOSURE_ZX32_64_32;CLOSURE_SUM_TOTAL;bus;CLOSURE_RD_WRITE_REGS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]) in
  closure_fetched_total closure_wb_vars cert;;

let closure_unscaled_roots =
  List.concat_map (fun half -> List.concat_map (fun signed -> List.map (fun control ->
    "u"^(if half then "H" else "B")^(if signed then (if control then "signedW" else "signedX")
    else (if control then "load" else "store")), closure_unscaled_narrow half signed control)
    [false;true]) [false;true]) [false;true] @
  List.concat_map (fun wide -> List.map (fun load -> "u"^(if wide then "X" else "W")^(if load then "load" else "store"),
    closure_unscaled_wide wide load) [false;true]) [false;true];;

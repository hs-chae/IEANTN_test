(* The unsigned immediate W/X load/store leaf. The imm12, Rn and Rt
   variables remain independent physical bit fields throughout. *)
let closure_imem_vars = [`n:5 word`;`i:12 word`;`d:5 word`];;

let closure_imem_raw wide load =
  let base = (if wide then 0xf9000000 else 0xb9000000) + (if load then 0x400000 else 0) in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(i:12 word) * 1024 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let b x = if x then `T` else `F` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldst] (INST
    [b wide,`x:bool`;b load,`ld:bool`;`i:12 word`,`imm12:12 word`;
     `n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`] (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (Immediate_Offset (word (val(i:12 word) * %d))))"
    (if load then "LDR" else "STR") (if wide then "XREG'" else "WREG'") (if wide then 8 else 4)) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_imem_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_imem_vars th;;

let closure_imem_full wide th =
  let out = MATCH_MP ISA_FETCH_SOME (SPECL closure_imem_vars th) in
  let out = REWRITE_RULE[CLOSURE_STR_ALL;CLOSURE_LDR_ALL;LET_DEF;LET_END_DEF;
    offset_address;offset_writeback;offset_writesback;CLOSURE_XREG_SP_EQ;CLOSURE_READ_REG_WPC;
    ISA_XREG_READ_PC;DIMINDEX_64;CLOSURE_BYTES64_EQ] out in
  let out = CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out in
  GENL closure_imem_vars (if wide then out else REWRITE_RULE[DIMINDEX_32;ARITH_RULE `32 DIV 8 = 4`;
    CLOSURE_WREG_X;READ_ZEROTOP_32;WRITE_ZEROTOP_32;ISA_XREG_READ_PC;CLOSURE_BYTES32_EQ] out);;

let closure_imem_certificate wide load =
  let full = closure_imem_full wide (closure_imem_raw wide load) in
  let bytes = if wide then 8 else 4 in
  let base = (if wide then 0xf9000000 else 0xb9000000) + (if load then 0x400000 else 0) in
  let rd = "(if d:5 word=word 31 then word 0 else read registers s d)" in
  let regs = if load then "(if d = word 31 then read registers s else write (element d) v (read registers s))"
             else "read registers s" in
  let value = if wide then "v" else "(word_zx v:int32)" in
  let constraint_ = if load then "z = read memory s"
                    else value ^ " = " ^ (if wide then rd else "word_zx "^rd) in
  let output = if load then "read memory s" else "z" in
  let guard = "(n:5 word = word 31 ==> val(read registers s n) MOD 16 = 0)" in
  let statement = Printf.sprintf
   "!n:5 word. !i:12 word. !d:5 word. !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%d + val i*1024 + val n*32 + val d):int32))) ==>
     (arm s t <=>
       if %s then ?a p (result:%s) z.
       closure_move_at (closure_word64_sum (read registers s n) (word (val i * %d)))
           (closure_word64_sum (read PC s) (word 4))
           (\\a v z. closure_bus (\\j:%d word. word_add a (word_zx j))
              (\\j:%d word. word(limb 8 (val %s) (val j)):byte) (read memory s) (%s) /\\ %s)
           (\\a p v z. armstate_RECORD p (%s) (read simdregisters s) (read flags s) z
             (CONS (%s (a,%d)) (read events s))) t a p %s z else T)"
       base guard (if wide then "int64" else "int32") bytes (if wide then 3 else 2) (if wide then 3 else 2)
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
  closure_fetched_total closure_imem_vars cert;;

let CLOSURE_IMM_XSTR = closure_imem_certificate true false;;
let CLOSURE_IMM_XLDR = closure_imem_certificate true true;;
let CLOSURE_IMM_WSTR = closure_imem_certificate false false;;
let CLOSURE_IMM_WLDR = closure_imem_certificate false true;;

let closure_imm_roots = ["immXstr",CLOSURE_IMM_XSTR;"immXldr",CLOSURE_IMM_XLDR;
  "immWstr",CLOSURE_IMM_WSTR;"immWldr",CLOSURE_IMM_WLDR];;

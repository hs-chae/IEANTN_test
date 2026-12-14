let closure_compare_vars = [`n:5 word`;`m:5 word`;`c:4 word`;`z:4 word`];;
let closure_compare_decode wide sub imm =
  let base = 0x3a400000 + (if wide then 0x80000000 else 0) +
             (if sub then 0x40000000 else 0) + (if imm then 0x800 else 0) in
  let raw = parse_term(Printf.sprintf
    "word(%d + val(m:5 word)*65536 + val(c:4 word)*4096 + val(n:5 word)*32 + val(z:4 word)):int32" base) in
  let leaf=hd(snd(snd(get_dt(Array.init 32 (fun i -> Some(base land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let rhsSlot=if imm then `imm5:5 word` else `Rm:5 word` and bit b=if b then `T` else `F` in
  let th=REWRITE_RULE[arm_ccop] (INST [bit wide,`sf:bool`;bit sub,`op:bool`; `m:5 word`,rhsSlot;
      `n:5 word`,`Rn:5 word`; `c:4 word`,`cond:4 word`;`z:4 word`,`nzcv:4 word`]
    (TRANS(SPEC raw decode)(INST[raw,isa_var] leaf))) in
  let reg=if wide then "XREG'" else "WREG'" in
  let target=parse_term(Printf.sprintf "SOME(arm_%s (%s n) (%s) z (Condition c))"
    (if sub then "CCMP" else "CCMN") reg (if imm then "rvalue(word_zx (m:5 word))" else reg^" m")) in
  let out=prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC(DISCH_ALL th) THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_compare_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_compare_vars out;;

let closure_compare_total i =
  let imm=i land 1<>0 and sub=i land 2<>0 and wide=i land 4<>0 in
  let raw=closure_compare_decode wide sub imm in
  let fetch=MATCH_MP ISA_FETCH_SOME (SPECL closure_compare_vars raw) in
  let act=REWRITE_RULE[CLOSURE_CCMP_ACTION;CLOSURE_CCMN_ACTION;CLOSURE_WREG_X;READ_ZEROTOP_32;
                       ISA_XREG_READ_PC;CLOSURE_READ_ZR;READ_RVALUE] fetch in
  let act=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) act in
  let src r = "(if "^r^":5 word=word 31 then word 0 else read registers s "^r^")" in
  let arg r = if wide then src r else "(word_zx "^src r^":int32)" in
  let rhs=if imm then (if wide then "(word_zx (m:5 word):int64)" else "(word_zx (m:5 word):int32)") else arg "m" in
  let base = 0x3a400000 + (if wide then 0x80000000 else 0) +
             (if sub then 0x40000000 else 0) + (if imm then 0x800 else 0) in
  let stmt=Printf.sprintf
   "!n m:5 word. !c z:4 word. !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%d + val m*65536 + val c*4096 + val n*32 + val z):int32))) ==>
    (arm s t <=> ?p. closure_word64_sum (read PC s) (word 4) p /\\
      closure_frame (read PC t) p t
        (armstate_RECORD p (read registers s) (read simdregisters s)
          (if closure_test_cc c (read flags s) then closure_cond_flags %s %s %s else z)
          (read memory s) (read events s)))" base (if sub then "T" else "F") (arg "n") rhs in
  let cert=prove(parse_term stmt,REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GEN_ALL act;CLOSURE_SUM_TOTAL;closure_frame] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN REWRITE_TAC[armstate_COMPONENTS] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]) in
  closure_fetched_total closure_compare_vars cert;;
let closure_compare_totals = Array.init 8 closure_compare_total;;
let CLOSURE_WCCMN_REG = closure_compare_totals.(0) and CLOSURE_WCCMN_IMM = closure_compare_totals.(1)
and CLOSURE_WCCMP_REG = closure_compare_totals.(2) and CLOSURE_WCCMP_IMM = closure_compare_totals.(3)
and CLOSURE_XCCMN_REG = closure_compare_totals.(4) and CLOSURE_XCCMN_IMM = closure_compare_totals.(5)
and CLOSURE_XCCMP_REG = closure_compare_totals.(6) and CLOSURE_XCCMP_IMM = closure_compare_totals.(7);;

(* Both models use the unsigned natural value to interpret every selected word.
   The frame term is the same imported equality on arbitrary typed carriers. *)
let closure_select_value = new_definition
 `closure_select_value op holds (x:N word) y (v:N word) <=>
    closure_frame (val v)
      (if holds then val x else if op=0 then val y
       else if op=1 then (val y + 1) MOD (2 EXP dimindex(:N))
       else if op=2 then 2 EXP dimindex(:N) - 1 - val y
       else (2 EXP dimindex(:N) - val y) MOD (2 EXP dimindex(:N))) T T`;;

let closure_select_ops = [|"CSEL","y",arm_CSEL; "CSINC","word_add y (word 1)",arm_CSINC;
    "CSINV","word_not y",arm_CSINV; "CSNEG","word_neg y",arm_CSNEG|];;
let closure_select_laws = Array.init 4 (fun i ->
  let _,v,_=closure_select_ops.(i) in
  prove(parse_term(Printf.sprintf "!h. !x y v:N word. closure_select_value %d h x y v <=> v=(if h then x else %s)" i v),
    REPEAT GEN_TAC THEN BOOL_CASES_TAC `h:bool` THEN
    REWRITE_TAC[closure_select_value;closure_frame;GSYM VAL_EQ;VAL_WORD_ADD;VAL_WORD_1;VAL_WORD_NOT;VAL_WORD_NEG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]));;

let closure_select_vars = [`n:5 word`;`m:5 word`;`d:5 word`;`c:4 word`];;
let closure_select_base wide op =
  0x1a800000 + (if wide then 0x80000000 else 0) +
    (if op land 2<>0 then 0x40000000 else 0) + (if op land 1<>0 then 0x400 else 0);;
let closure_select_decode wide op =
  let base=closure_select_base wide op and name,_,_=closure_select_ops.(op) in
  let raw=parse_term(Printf.sprintf
      "word(%d + val(m:5 word)*65536 + val(c:4 word)*4096 + val(n:5 word)*32 + val(d:5 word)):int32" base) in
  let leaf=hd(snd(snd(get_dt(Array.init 32 (fun i -> Some(base land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let bit b=if b then `T` else `F` in
  let row=REWRITE_RULE[arm_csop] (INST [bit wide,`sf:bool`;bit (op land 2<>0),`op:bool`;
    bit (op land 1<>0),`o2:bool`;`m:5 word`,`Rm:5 word`;`n:5 word`,`Rn:5 word`;`d:5 word`,`Rd:5 word`;
    `c:4 word`,`cond:4 word`] (TRANS (SPEC raw decode) (INST[raw,isa_var] leaf))) in
  let reg=if wide then "XREG'" else "WREG'" in
  let target=parse_term(Printf.sprintf "SOME(arm_%s (%s d) (%s n) (%s m) (Condition c))" name reg reg reg) in
  let d=prove(mk_eq(mk_comb(`decode`,raw),target),MATCH_MP_TAC(DISCH_ALL row) THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_select_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in GENL closure_select_vars d;;

let closure_select_total i =
  let wide=i>=4 and op=i mod 4 in
  let base=closure_select_base wide op and _,_,action=closure_select_ops.(op) in
  let raw=closure_select_decode wide op in
  let fetch=MATCH_MP ISA_FETCH_SOME (SPECL closure_select_vars raw) in
  let act=REWRITE_RULE[action;assign;CLOSURE_WREG_X;WRITE_ZEROTOP_32;READ_ZEROTOP_32;ISA_XREG_READ_PC;
                       CLOSURE_CONDITION_ALL;CLOSURE_READ_ZR] fetch in
  let act=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) act in
  let src r="(if "^r^":5 word=word 31 then word 0 else read registers s "^r^")" in
  let arg r=if wide then src r else "(word_zx "^src r^":int32)" in
  let reg=if wide then "v" else "(word_zx v:int64)" in
  let stmt=Printf.sprintf
   "!n m d:5 word. !c:4 word. !s t. aligned_bytes_loaded s (read PC s)
    (bytelist_of_num 4 (val(word(%d + val m*65536 + val c*4096 + val n*32 + val d):int32))) ==>
    (arm s t <=> ?p v. closure_word64_sum (read PC s) (word 4) p /\\
       closure_select_value %d (closure_test_cc c (read flags s)) %s %s v /\\
       closure_frame (read PC t) p t
       (armstate_RECORD p (if d=word 31 then read registers s else write (element d) %s (read registers s))
        (read simdregisters s) (read flags s) (read memory s) (read events s)))" base op (arg "n") (arg "m") reg in
  let cert=prove(parse_term stmt, REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GEN_ALL act;CLOSURE_SUM_TOTAL;closure_select_laws.(op);closure_frame;CLOSURE_RD_WRITE_REGS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]) in
  closure_fetched_total closure_select_vars cert;;
let closure_select_totals = Array.init 8 closure_select_total;;
let CLOSURE_WCSEL_TOTAL = closure_select_totals.(0) and CLOSURE_WCSINC_TOTAL = closure_select_totals.(1)
and CLOSURE_WCSINV_TOTAL = closure_select_totals.(2) and CLOSURE_WCSNEG_TOTAL = closure_select_totals.(3)
and CLOSURE_XCSEL_TOTAL = closure_select_totals.(4) and CLOSURE_XCSINC_TOTAL = closure_select_totals.(5)
and CLOSURE_XCSINV_TOTAL = closure_select_totals.(6) and CLOSURE_XCSNEG_TOTAL = closure_select_totals.(7);;

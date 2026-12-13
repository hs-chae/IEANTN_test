(* Every fetched W/X variable shift in source row SB.294. Both ports use
   complete Boolean digit functions, with natural numbers as bit indices. *)
let closure_shift_digits = new_definition
 `closure_shift_digits op (x:N word) y (z:N word) <=>
    let k=val (y:N word) MOD dimindex(:N) in
    closure_frame (\i. bit i z)
      (\i. if op=0 then k<=i /\ i<dimindex(:N) /\ bit (i-k) x
           else if op=1 then bit (i+k) x
           else if op=2 then (if i+k<dimindex(:N) then bit (i+k) x
                              else i<dimindex(:N) /\ bit (dimindex(:N)-1) x)
           else (if i+k<dimindex(:N) then bit (i+k) x
                 else i<dimindex(:N) /\ bit ((i+k)-dimindex(:N)) x)) T T`;;

let closure_shift_ops = [|"LSLV","word_jshl",arm_LSLV; "LSRV","word_jushr",arm_LSRV;
                          "ASRV","word_jshr",arm_ASRV; "RORV","word_jror",arm_RORV|];;
let closure_shift_digits_law code =
  let _,w,_ = closure_shift_ops.(code) in
  let s = Printf.sprintf "!x y z:N word. closure_shift_digits %d x y z <=> z = %s x y" code w in
  prove(parse_term s, REPEAT GEN_TAC THEN
    REWRITE_TAC[closure_shift_digits;LET_DEF;LET_END_DEF;closure_frame;FUN_EQ_THM;
      WORD_EQ_BITS;word_jshl;word_jushr;word_jshr;word_jror;BIT_WORD_SHL;BIT_WORD_USHR;
      BIT_WORD_ISHR;BIT_WORD_ROR] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let CLOSURE_LSL_BITS = closure_shift_digits_law 0;;
let CLOSURE_LSR_BITS = closure_shift_digits_law 1;;
let CLOSURE_ASR_BITS = closure_shift_digits_law 2;;
let CLOSURE_ROR_BITS = closure_shift_digits_law 3;;
let CLOSURE_SHIFT_BITS_LAWS = [CLOSURE_LSL_BITS;CLOSURE_LSR_BITS;CLOSURE_ASR_BITS;CLOSURE_ROR_BITS];;

let closure_shift_decode wide op =
  let name,_,_ = closure_shift_ops.(op) in
  let base = (if wide then 0x9ac02000 else 0x1ac02000) + 1024*op in
  let raw = parse_term (Printf.sprintf
    "word(%d + val(m:5 word)*65536 + val(n:5 word)*32 + val(d:5 word)):int32" base) in
  let leaf = hd(snd(snd(get_dt (Array.init 32 (fun i -> Some(base land(1 lsl i) <> 0)))
                                  (Lazy.force isa_add_pos)))) in
  let ctrl = parse_term(Printf.sprintf "word %d:2 word" op) in
  let row = CONV_RULE(DEPTH_CONV BITMATCH_CONV) (REWRITE_RULE[arm_lsvop] (INST
    [(if wide then `T` else `F`),`sf:bool`; ctrl,`op2:2 word`; `m:5 word`,`Rm:5 word`;
     `n:5 word`,`Rn:5 word`;`d:5 word`,`Rd:5 word`] (TRANS (SPEC raw decode) (INST[raw,isa_var] leaf)))) in
  let reg = if wide then "XREG'" else "WREG'" in
  let target = parse_term(Printf.sprintf "SOME(arm_%s (%s d) (%s n) (%s m))" name reg reg reg) in
  let out = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC(DISCH_ALL row) THEN
    MAP_EVERY SPEC_TAC [`m:5 word`,`m:5 word`;`d:5 word`,`d:5 word`;`n:5 word`,`n:5 word`] THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL [`n:5 word`;`m:5 word`;`d:5 word`] out;;

let closure_shift_full wide op =
  let d = SPECL [`n:5 word`;`m:5 word`;`d:5 word`] (closure_shift_decode wide op) in
  let _,_,action = closure_shift_ops.(op) in
  let f = REWRITE_RULE[action;LET_DEF;LET_END_DEF;assign;CLOSURE_WREG_X;
                       WRITE_ZEROTOP_32;READ_ZEROTOP_32;ISA_XREG_READ_PC] (MATCH_MP ISA_FETCH_SOME d) in
  GENL [`n:5 word`;`m:5 word`;`d:5 word`] f;;
let closure_shift_fulls = Array.init 8 (fun i -> closure_shift_full (i>=4) (i mod 4));;

let closure_shift_certificate wide op =
  let base = (if wide then 0x9ac02000 else 0x1ac02000)+1024*op in
  let read r = "(if ("^r^":5 word)=word 31 then word 0 else read registers s "^r^")" in
  let arg r = if wide then read r else "(word_zx "^read r^":int32)" in
  let reg = if wide then "v" else "(word_zx v:int64)" in
  let s = Printf.sprintf
   "!n m d:5 word. !s t. aligned_bytes_loaded s (read PC s)
    (bytelist_of_num 4 (val(word(%d + val m*65536 + val n*32 + val d):int32))) ==>
    (arm s t <=> ?p v. closure_word64_sum (read PC s) (word 4) p /\\
       closure_shift_digits %d %s %s v /\\ closure_frame (read PC t) p t
       (armstate_RECORD p (if d=word 31 then read registers s else write (element d) %s (read registers s))
         (read simdregisters s) (read flags s) (read memory s) (read events s)))"
       base op (arg "n") (arg "m") reg in
  let full = closure_shift_fulls.((if wide then 4 else 0)+op) in
  prove(parse_term s,REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[full;CLOSURE_SUM_TOTAL;List.nth CLOSURE_SHIFT_BITS_LAWS op;closure_frame;
                 CLOSURE_READ_ZR;CLOSURE_RD_WRITE_REGS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;
let closure_shift_totals = Array.init 8 (fun i ->
  closure_family_total (closure_shift_certificate (i>=4) (i mod 4)));;
let CLOSURE_WLSLV_TOTAL = closure_shift_totals.(0)
and CLOSURE_WLSRV_TOTAL = closure_shift_totals.(1)
and CLOSURE_WASRV_TOTAL = closure_shift_totals.(2)
and CLOSURE_WRORV_TOTAL = closure_shift_totals.(3)
and CLOSURE_XLSLV_TOTAL = closure_shift_totals.(4)
and CLOSURE_XLSRV_TOTAL = closure_shift_totals.(5)
and CLOSURE_XASRV_TOTAL = closure_shift_totals.(6)
and CLOSURE_XRORV_TOTAL = closure_shift_totals.(7);;

(* Every result is the residue of an explicit integer expression. *)
let closure_integer_word = new_definition
 `closure_integer_word e (v:N word) <=>
   closure_frame (&(val v):int) (e rem (&2 pow dimindex(:N))) T T`;;
let CLOSURE_INTEGER_WORD = prove
 (`!e (v:N word). closure_integer_word e v <=> v=iword e`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&(val(iword e:N word)) = e rem (&2 pow dimindex(:N))` (fun th ->
    REWRITE_TAC[closure_integer_word;closure_frame;GSYM th;INT_OF_NUM_EQ;VAL_EQ]) THEN
  SIMP_TAC[VAL_IVAL_REM;INT_REM_IVAL_IWORD;LE_REFL]);;

let closure_multiply_pair row =
  let high=(row=4 || row=5) and long=(row>=6) in
  let wide=(row>=2) and sub=(row land 1 <> 0) in
  let base=(if row<4 then (if wide then 0x9b000000 else 0x1b000000)
            else if row=4 then 0x9bc07c00 else if row=5 then 0x9b407c00 else 0x9ba00000) +
           (if sub && not high then 0x8000 else 0) in
  let n=`n:5 word` and m=`m:5 word` and d=`d:5 word` and a=`a:5 word` in
  let vars=if high then [n;m;d] else [n;m;d;a] in
  let bits b=if b then `T` else `F` in
  let env=[n,`Rn:5 word`;m,`Rm:5 word`;d,`Rd:5 word`] @
          (if row<4 then [bits wide,`sf:bool`] else []) @
          (if high then [] else [bits sub,`o0:bool`;a,`Ra:5 word`]) in
  let raw=Printf.sprintf "word(%d + val(m:5 word)*65536 + %sval(n:5 word)*32 + val(d:5 word)):int32"
    base (if high then "" else "val(a:5 word)*1024 + ") in
  let term=parse_term raw in
  let leaf=hd(snd(snd(get_dt(Array.init 32 (fun i->Some(base land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let th=REWRITE_RULE[] (TRANS(SPEC term decode)(INST((term,isa_var)::env) leaf)) in
  let dec=prove(concl th,MATCH_MP_TAC(DISCH_ALL th) THEN
    MAP_EVERY (fun x->SPEC_TAC(x,x)) vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  let fetch=MATCH_MP ISA_FETCH_SOME dec in
  let act=REWRITE_RULE[ARM_MADD_ALT;arm_MSUB;arm_SMULH;arm_UMULH;arm_UMADDL;arm_UMSUBL;
    LET_DEF;LET_END_DEF;assign;CLOSURE_WREG_X;WRITE_ZEROTOP_32;READ_ZEROTOP_32;ISA_XREG_READ_PC;CLOSURE_READ_ZR] fetch in
  let act=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) act in
  let src r trunc=
    let x="(if "^r^":5 word=word 31 then word 0 else read registers s "^r^")" in
    if trunc then "(word_zx "^x^":int32)" else x in
  let arg r=src r ((not wide) || (long && r<>"a")) in
  let nat r="val "^arg r and sign r="ival "^arg r in
  let expr=if row=4 then "&(("^nat "n"^" * "^nat "m"^") DIV (2 EXP 64))"
    else if row=5 then "((("^sign "n"^") * ("^sign "m"^")) div (&2 pow 64))"
    else if long then (if sub then "&("^nat "a"^") - &("^nat "n"^") * &("^nat "m"^")"
                       else "&("^nat "a"^" + "^nat "n"^" * "^nat "m"^")")
    else "("^sign "a"^") "^(if sub then "-" else "+")^" ("^sign "n"^") * ("^sign "m"^")" in
  let stmt=Printf.sprintf "aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(%s))) ==>
    (arm s t <=> ?p v. closure_word64_sum (read PC s) (word 4) p /\\ closure_integer_word (%s) v /\\
     closure_frame (read PC t) p t (armstate_RECORD p
       (if d=word 31 then read registers s else write (element d) %s (read registers s))
       (read simdregisters s) (read flags s) (read memory s) (read events s)))"
    raw expr (if wide then "v" else "(word_zx (v:int32):int64)") in
  let cert=prove(list_mk_forall(vars@[`s:armstate`;`t:armstate`],parse_term stmt),
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[GEN_ALL act;CLOSURE_SUM_TOTAL;CLOSURE_INTEGER_WORD;
      closure_frame;CLOSURE_RD_WRITE_REGS;DIMINDEX_64;GSYM WORD_IWORD] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]) in
  GENL vars dec,closure_fetched_total vars cert;;
let closure_multiply_pairs = Array.init 8 closure_multiply_pair;;
let closure_multiply row = snd closure_multiply_pairs.(row);;
let closure_multiply_totals = Array.map snd closure_multiply_pairs;;
let closure_multiply_decodes = Array.map fst closure_multiply_pairs;;
let CLOSURE_WMADD_TOTAL=closure_multiply_totals.(0) and CLOSURE_WMSUB_TOTAL=closure_multiply_totals.(1)
and CLOSURE_XMADD_TOTAL=closure_multiply_totals.(2) and CLOSURE_XMSUB_TOTAL=closure_multiply_totals.(3)
and CLOSURE_UMULH_TOTAL=closure_multiply_totals.(4) and CLOSURE_SMULH_TOTAL=closure_multiply_totals.(5)
and CLOSURE_UMADDL_TOTAL=closure_multiply_totals.(6) and CLOSURE_UMSUBL_TOTAL=closure_multiply_totals.(7);;

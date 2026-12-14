(* Every conditional immediate branch updates just the PC and history. *)
let closure_cond_jump = new_definition
 `closure_cond_jump taken off s t <=>
    ?a p. closure_word64_sum (read PC s) off a /\ closure_word64_sum (read PC s) (word 4) p /\
          closure_frame (read PC t) (if taken then a else p) t
            (armstate_RECORD (if taken then a else p) (read registers s) (read simdregisters s)
              (read flags s) (read memory s)
              (CONS (EventJump (read PC s,(if taken then a else p),taken)) (read events s)))`;;

let closure_offset_law width =
  let bound=1 lsl width and scale=width+2 in
  let goal=Printf.sprintf "!f:%d word. ival(word_sx (word(val f * 4):%d word):int64) =
       if val f < %d then &(4 * val f) else &(4 * val f) - &%d" width scale (bound/2) (bound*4) in
  let fin=parse_term(Printf.sprintf "x < %d ==> x * 4 < %d" bound (bound*4))
  and half=parse_term(Printf.sprintf "x * 4 < %d <=> x < %d" (bound*2) (bound/2))
  and half'=parse_term(Printf.sprintf "4 * x < %d <=> x < %d" (bound*2) (bound/2)) in
  prove(parse_term goal,GEN_TAC THEN
    SIMP_TAC[IVAL_WORD_SX; ARITH_RULE(parse_term(Printf.sprintf "%d <= 64" scale)); DIMINDEX_64;
      (DEPTH_CONV DIMINDEX_CONV (parse_term(Printf.sprintf "dimindex(:%d)" scale)))] THEN
    REWRITE_TAC[ival;VAL_WORD] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    MP_TAC(ISPEC (parse_term(Printf.sprintf "f:%d word" width)) VAL_BOUND) THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE fin;ARITH_RULE half;MULT_AC] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE half']);;
let CLOSURE_BRANCH_OFFSET19 = closure_offset_law 19;;
let CLOSURE_BRANCH_OFFSET14 = closure_offset_law 14;;

let closure_cond_branch family wide nz =
  let flag=family=0 and cb=family=1 in
  let width=if family=2 then 14 else 19 in
  let f=parse_term(Printf.sprintf "f:%d word" width) and reg=`r:5 word` and c=`c:4 word` and b=`b:5 word` in
  let vars=if flag then [f;c] else if cb then [f;reg] else [f;reg;b] in
  let bits x=if x then `T` else `F` in
  let base=if flag then 0x54000000 else
     (if cb then 0x34000000 else 0x36000000)+(if wide then 0x80000000 else 0)+(if nz then 0x1000000 else 0) in
  let imm=f,parse_term(Printf.sprintf "imm%d:%d word" width width) in
  let env=if flag then [imm;c,`cond:4 word`] else if cb then
    [imm;reg,`Rt:5 word`;bits wide,`sf:bool`;bits nz,`op:bool`]
    else [imm;reg,`Rt:5 word`;b,`b40:5 word`;bits wide,`b5:bool`;bits nz,`op:bool`] in
  let raw=Printf.sprintf "word(%d + %sval(f:%d word)*32 + val(%s)):int32" base
    (if family=2 then "val(b:5 word)*524288 + " else "") width (if flag then "c:4 word" else "r:5 word") in
  let leaf=hd(snd(snd(get_dt (Array.init 32 (fun i->Some(base land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let term=parse_term raw in
  let th=REWRITE_RULE[] (TRANS(SPEC term decode)(INST((term,isa_var)::env) leaf)) in
  let dec=prove(concl th, MATCH_MP_TAC (DISCH_ALL th) THEN
    MAP_EVERY (fun v->SPEC_TAC(v,v)) vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  let fetch=MATCH_MP ISA_FETCH_SOME dec in
  let act=REWRITE_RULE[arm_Bcond;arm_CBNZ;arm_CBZ;arm_TBNZ;arm_TBZ;LET_DEF;LET_END_DEF;assign;SEQ;
    CLOSURE_CONDITION_ALL;CLOSURE_WREG_X;READ_ZEROTOP_32;ISA_XREG_READ_PC;CLOSURE_READ_ZR] fetch in
  let act=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
                    TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV) act in
  let act=REWRITE_RULE[WORD_RULE `word_sub (word_add p a) a:int64=p`; ADD_CLAUSES] act in
  let src="(if r:5 word=word 31 then word 0 else read registers s r)" in
  let src=if wide then src else "(word_zx "^src^":int32)" in
  let condition=if flag then "closure_test_cc c (read flags s)" else if cb then
    (if nz then "~" else "")^"("^src^"=word 0)" else
    (if nz then "" else "~")^"(bit ("^(if wide then "32 + " else "")^"val(b:5 word)) "^src^")" in
  let stmt=Printf.sprintf "aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(%s))) ==>
     (arm s t <=> closure_cond_jump (%s) (word_sx (word(val(f:%d word)*4):%d word)) s t)"
       raw condition width (width+2) in
  let cert=prove(list_mk_forall(vars@[`s:armstate`;`t:armstate`],parse_term stmt),
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[GEN_ALL act;closure_cond_jump;CLOSURE_SUM_TOTAL;closure_frame] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS] THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
    MESON_TAC[]) in
  closure_fetched_total vars cert;;
let CLOSURE_BCOND_TOTAL = closure_cond_branch 0 false false;;
let CLOSURE_WCBZ_TOTAL = closure_cond_branch 1 false false;;
let CLOSURE_WCBNZ_TOTAL = closure_cond_branch 1 false true;;
let CLOSURE_XCBZ_TOTAL = closure_cond_branch 1 true false;;
let CLOSURE_XCBNZ_TOTAL = closure_cond_branch 1 true true;;
let CLOSURE_WTBZ_TOTAL = closure_cond_branch 2 false false;;
let CLOSURE_WTBNZ_TOTAL = closure_cond_branch 2 false true;;
let CLOSURE_XTBZ_TOTAL = closure_cond_branch 2 true false;;
let CLOSURE_XTBNZ_TOTAL = closure_cond_branch 2 true true;;

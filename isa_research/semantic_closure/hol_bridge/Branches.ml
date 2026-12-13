(* Instantiate the prior original-HOL raw decoder and fetch theorem producers,
   then derive the observation law for every successor, including existence. *)
let closure_branch_rows link =
  let name,base,word = if link then "BL",0x94000000,"2483027968"
                       else "B",0x14000000,"335544320" in
  let rows = isa_raw_branch name base `imm26:26 word`
    ("word ("^word^" + val (imm26:26 word)):int32")
    [(if link then `T` else `F`),`op:bool`]
    ("SOME (arm_"^name^" (word (val (imm26:26 word) * 4)))") in
  let raw = GEN_ALL (assoc ("ISA_RAW_"^name) rows)
  and full = GEN_ALL (assoc ("ISA_FETCHED_"^name) rows) in
  let stmt = parse_term (Printf.sprintf
    "!imm26:26 word. !s. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%s + val imm26):int32))) ==>
     (?t. arm s t) /\\
     (!t. arm s t ==> 
       let target = word_add (read PC s) (word_sx (word(val imm26 * 4):28 word)) in
       read PC t = target /\\
       read events t = CONS (EventJump (read PC s,target,T)) (read events s) /\\
       read X30 t = %s)" word
     (if link then "word_add (read PC s) (word 4)" else "read X30 s")) in
  let outcome = prove(stmt,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[full;LET_DEF;LET_END_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[] THEN
    MESON_TAC[]) in raw,full,outcome;;
let CLOSURE_B_RAW,CLOSURE_B_FULL,CLOSURE_B_OUTCOME = closure_branch_rows false;;
let CLOSURE_BL_RAW,CLOSURE_BL_FULL,CLOSURE_BL_OUTCOME = closure_branch_rows true;;

let CLOSURE_FETCH_MISALIGNED = prove
 (`!s t. ~(4 divides val(read PC s)) ==> ~arm s t`,
  REWRITE_TAC[arm;arm_decode;aligned_bytes_loaded] THEN MESON_TAC[]);;

let CLOSURE_BRANCH_OFFSET_SIGNED = prove
 (`!f:26 word. ival(word_sx (word(val f * 4):28 word):int64) =
    if val f < 33554432 then &(4 * val f) else &(4 * val f) - &268435456`,
  GEN_TAC THEN
  SIMP_TAC[IVAL_WORD_SX; ARITH_RULE `28 <= 64`; DIMINDEX_64;
           (DEPTH_CONV DIMINDEX_CONV `dimindex(:28)`)] THEN
  REWRITE_TAC[ival;VAL_WORD] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `f:26 word` VAL_BOUND) THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 67108864 ==> x * 4 < 268435456`;
               ARITH_RULE `x * 4 < 134217728 <=> x < 33554432`; MULT_AC] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `4 * x < 134217728 <=> x < 33554432`]);;

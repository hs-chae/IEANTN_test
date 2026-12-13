(* A fetched instruction selects precisely one HOL action, even when that
   action allows arbitrary post-states. No history/event projection here. *)

let ISA_FETCH_SOME = prove
 (`!w i. decode w = SOME i ==> !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val w)) ==>
    (arm s t <=> i (write PC (word_add (read PC s) (word 4)) s) t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `arm_decode s (read PC s) i` ASSUME_TAC THENL
   [REWRITE_TAC[arm_decode] THEN EXISTS_TAC `w:int32` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[arm; arm_execute; SEQ] THEN ASM_MESON_TAC[arm_decode_unique]]);;

let ISA_LOADED_WORD_UNIQUE = prove
 (`!s pc (a:int32) (b:int32).
     aligned_bytes_loaded s pc (bytelist_of_num 4 (val a)) ==>
     aligned_bytes_loaded s pc (bytelist_of_num 4 (val b)) ==> a = b`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun a -> DISCH_THEN(fun b ->
    let same = REWRITE_RULE[LENGTH_BYTELIST_OF_NUM]
      (MATCH_MP (MATCH_MP aligned_bytes_loaded_unique a) b) in
    ACCEPT_TAC(REWRITE_RULE[NUM_OF_BYTELIST_OF_NUM; GSYM CONG;
      ARITH_RULE `256 EXP 4 = 2 EXP 32`; SYM DIMINDEX_32; GSYM WORD_EQ; WORD_VAL]
      (AP_TERM `num_of_bytelist` same)))));;

let ISA_FETCH_NONE = prove
 (`!w. decode w = NONE ==> !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val w)) ==> ~(arm s t)`,
  REWRITE_TAC[arm; arm_decode] THEN MESON_TAC[ISA_LOADED_WORD_UNIQUE; option_DISTINCT]);;

let ISA_LDP_DUPLICATE = prove
 (`!rt:(armstate,N word)component. !rn off s t. arm_LDP rt rt rn off s t`,
  REWRITE_TAC[arm_LDP; LET_DEF; LET_END_DEF; ASSIGNS; assign; WRITE_ENTIRETY] THEN MESON_TAC[]);;

let ISA_STR_BAD_SP = prove
 (`!rt:(armstate,N word)component. !off s t.
     ~(aligned 16 (read SP s)) ==> arm_STR rt SP off s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[arm_STR; LET_DEF; LET_END_DEF; ASSIGNS; assign; WRITE_ENTIRETY] THEN MESON_TAC[]);;

let ISA_B_TARGET = prove
 (`!off s t. arm_B off s t <=>
     let pc = word_sub (read PC s) (word 4) in
     let dst = word_add pc (word_sx off) in
     t = write events (CONS (EventJump (pc,dst,T)) (read events s))
                      (write PC dst s)`,
  REWRITE_TAC[arm_B; LET_DEF; LET_END_DEF; SEQ; assign; EQ_SYM_EQ]);;

let ISA_BL_TARGET = prove
 (`!off s t. arm_BL off s t <=>
     let next = read PC s in let pc = word_sub next (word 4) in
     let dst = word_add pc (word_sx off) in
     t = write events (CONS (EventJump (pc,dst,T)) (read events s))
                      (write PC dst (write X30 next s))`,
  REWRITE_TAC[arm_BL; LET_DEF; LET_END_DEF; SEQ; assign; EQ_SYM_EQ]);;

let ISA_RET_TARGET = prove
 (`!rn s t. arm_RET rn s t <=>
     let pc = word_sub (read PC s) (word 4) in let dst = read rn s in
     t = write events (CONS (EventJump (pc,dst,T)) (read events s)) (write PC dst s)`,
  REWRITE_TAC[arm_RET; LET_DEF; LET_END_DEF; SEQ; assign; EQ_SYM_EQ]);;

let ISA_FCSEL_BITS = prove
 (`!rd rn rm cc size s t. arm_FCSEL rd rn rm cc size s t <=>
     t = write rd (word_subword
       (if condition_semantics cc s then read rn s else read rm s :int128)
       (0,size):int128) s`,
  REWRITE_TAC[arm_FCSEL; LET_DEF; LET_END_DEF; assign; EQ_SYM_EQ]);;

let ISA_ADD_WORD = prove
 (`!rd:(armstate,N word)component. !rn rm s t. arm_ADD rd rn rm s t <=>
     t = write rd (word_add (read rn s) (read rm s)) s`,
  REWRITE_TAC[arm_ADD; LET_DEF; LET_END_DEF; assign; EQ_SYM_EQ]);;

let ISA_ADDS_NZCV = prove
 (`!rd:(armstate,N word)component. !rn rm s t. arm_ADDS rd rn rm s t <=>
     let a = read rn s in let b = read rm s in let z = word_add a b in
     t = write VF (~(ival a + ival b = ival z))
          (write CF (~(val a + val b = val z))
           (write ZF (val z = 0) (write NF (ival z < &0) (write rd z s))))`,
  REWRITE_TAC[arm_ADDS; LET_DEF; LET_END_DEF; SEQ; assign; EQ_SYM_EQ]);;

(* A mask describes an entire rejected encoding cube. For each original
   pattern, skip it by a genuinely incompatible fixed bit. HOL proves each
   skip and the mask-to-bit implications; no SAT result is imported. *)
let isa_reject_cube mask value =
  let expr = rhs (concl isa_decode_th) in
  let arms = bm_analyze_clauses 32 (rand expr) in
  let rec skip tm = function
  | [] -> BM_FIRST_CASE_CONV tm
  | row::more ->
    let i = List.find (fun i -> mask land (1 lsl i) <> 0 &&
      row.(i) = Some (value land (1 lsl i) = 0)) (0--31) in
    let th = bm_skip_clause (pat_to_bit false (mk_small_numeral i)) tm in
    TRANS th (skip (rhs (concl th)) more) in
  let th = TRANS isa_decode_th (skip expr arms) in
  let pre = list_mk_icomb "word_and" [isa_var; isa_word mask] in
  let cond = mk_eq (pre, isa_word value) in
  let guard = prove(mk_imp(cond,list_mk_conj (hyp th)), BITBLAST_TAC) in
  GEN isa_var (DISCH cond (itlist PROVE_HYP (CONJUNCTS (UNDISCH guard)) th));;

let ISA_UDIV_NONE = isa_reject_cube 0x7fe0fc00 0x1ac00800;;
let ISA_SDIV_NONE = isa_reject_cube 0x7fe0fc00 0x1ac00c00;;

let ISA_UDIV_FETCH_STUCK = prove
 (`!w:int32. !s t. word_and w (word 0x7fe0fc00) = word 0x1ac00800 /\
     aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val w)) ==> ~(arm s t)`,
  MESON_TAC[ISA_UDIV_NONE; ISA_FETCH_NONE]);;

let ISA_MISALIGNED_PC_STUCK = prove
 (`!s t. ~(4 divides val (read PC s)) ==> ~(arm s t)`,
  REWRITE_TAC[arm; arm_decode; aligned_bytes_loaded] THEN MESON_TAC[]);;

let ISA_LDP_XZR_XZR_ANY = REWRITE_RULE[ISA_LDP_DUPLICATE]
  (MATCH_MP ISA_FETCH_SOME (isa_decode 0xa9407c1f));;

let ISA_FETCH_NOP = REWRITE_RULE[arm_NOP]
  (MATCH_MP ISA_FETCH_SOME (isa_decode 0xd503201f));;

let isa_closed_row oc (name,th) =
  if hyp th <> [] then failwith ("open theorem " ^ name);
  Printf.fprintf oc "%s\t%s\n" name (isa_text (GEN_ALL th));;

let isa_families outfile =
  let oc = open_out outfile in
  List.iter (isa_closed_row oc)
    ["ISA_FETCH_SOME",ISA_FETCH_SOME; "ISA_FETCH_NONE",ISA_FETCH_NONE;
     "ISA_LOADED_WORD_UNIQUE",ISA_LOADED_WORD_UNIQUE;
     "ISA_LDP_DUPLICATE",ISA_LDP_DUPLICATE; "ISA_STR_BAD_SP",ISA_STR_BAD_SP;
     "ISA_B_TARGET",ISA_B_TARGET; "ISA_BL_TARGET",ISA_BL_TARGET;
     "ISA_RET_TARGET",ISA_RET_TARGET; "ISA_ADD_WORD",ISA_ADD_WORD;
     "ISA_ADDS_NZCV",ISA_ADDS_NZCV; "ISA_FCSEL_BITS",ISA_FCSEL_BITS;
     "ISA_UDIV_FETCH_STUCK",ISA_UDIV_FETCH_STUCK; "ISA_MISALIGNED_PC_STUCK",ISA_MISALIGNED_PC_STUCK;
     "ISA_LDP_XZR_XZR_ANY",ISA_LDP_XZR_XZR_ANY; "ISA_FETCH_NOP",ISA_FETCH_NOP;
     "ISA_UDIV_NONE",ISA_UDIV_NONE; "ISA_SDIV_NONE",ISA_SDIV_NONE;
     "UPSTREAM_BL_DECODE",decode_encode_BL; "UPSTREAM_ADD64_DECODE",decode_encode_ADD_rri64];
  close_out oc;;

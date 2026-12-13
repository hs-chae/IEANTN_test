(* Structural decode theorem for all logical-immediate operands in both original
   widths. The field alphabet and table leaf come from the native decoder. *)
let logical_iw = `logical_iw:int32`;;
let logical_tree = lazy(snd(bm_build_pos_tree (rhs(concl(SPEC logical_iw decode)))));;

let logical_raw sf opcode nbit rotation =
  let base = 0x12000000 lor (if sf then 1 lsl 31 else 0) lor
      (opcode lsl 29) lor (if nbit then 1 lsl 22 else 0) in
  parse_term(Printf.sprintf
    "word (%d + val (%s:6 word) * 2 EXP 16 + val (imms:6 word) * 2 EXP 10 + val (rn:5 word) * 2 EXP 5 + val (rd:5 word)):int32"
    base rotation);;

let logical_fields sf opcode nbit =
  let raw = logical_raw sf opcode nbit "immr" in
  let leaf = hd(snd(snd(get_dt (Array.init 32 (fun k -> Some (0x12000000 land (1 lsl k) <> 0)))
    (Lazy.force logical_tree)))) in
  let boolean b = if b then `T` else `F` in
  let cv = INST [boolean sf,`sf:bool`; boolean nbit,`N:bool`;
    mk_comb(`word:num->2 word`,mk_small_numeral opcode),`opc:2 word`;
    `rn:5 word`,`Rn:5 word`; `rd:5 word`,`Rd:5 word`] in
  let eq = TRANS (SPEC raw decode) (cv (INST [raw,logical_iw] leaf)) in
  let clean = prove(concl eq, MATCH_MP_TAC (DISCH_ALL eq) THEN
    MAP_EVERY SPEC_TAC [`rd:5 word`,`rd:5 word`; `rn:5 word`,`rn:5 word`;
      `imms:6 word`,`imms:6 word`; `immr:6 word`,`immr:6 word`] THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC (DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  REWRITE_RULE[] clean;;

let LOGICAL_MOD_ADD = prove
 (`!u v k. u MOD k = v MOD k ==> !i. (i + u) MOD k = (i + v) MOD k`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC[]);;

let LOGICAL_MASK_MOD = prove
 (`!b (r:6 word) r' (s:6 word).
    let k = 2 EXP (6 - word_clz (word_join (word1 b) (word_not s):7 word)) in
    val r MOD k = val r' MOD k ==>
    (decode_bitmask b r s : (A word)option) = decode_bitmask b r' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN (ASSUME_TAC o MATCH_MP LOGICAL_MOD_ADD) THEN
  ASM_REWRITE_TAC[decode_bitmask;LET_DEF;LET_END_DEF]);;

let logical_alias sf op nbit =
  let eq = logical_fields sf op nbit in
  let boolterm = if nbit then "T" else "F" in
  let premise = parse_term(Printf.sprintf
    "val (immr:6 word) MOD (2 EXP (6 - word_clz (word_join (word1 %s) (word_not (imms:6 word)):7 word))) = val (immr2:6 word) MOD (2 EXP (6 - word_clz (word_join (word1 %s) (word_not imms):7 word)))"
    boolterm boolterm) in
  let ty=if sf then `:64` else `:32` in
  let mask=REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL [(if nbit then `T` else `F`);`immr:6 word`;`immr2:6 word`;`imms:6 word`]
      (INST_TYPE [ty,`:A`] LOGICAL_MASK_MOD)) in
  let adjusted = INST [`immr2:6 word`,`immr:6 word`] eq in
  let left = rhs(concl eq) and right = rhs(concl adjusted) in
  let changed = if aconv left right then REFL left else
    let fact = MP mask (ASSUME premise) in
    (ONCE_DEPTH_CONV (fun t ->
      if aconv t (lhs(concl fact)) then fact else failwith "different occurrence")) left in
  let pair = TRANS eq (TRANS changed (SYM adjusted)) in
  let answer = GEN_ALL(DISCH premise pair) in
  if hyp answer <> [] then failwith "open raw alias";
  answer;;

let LOGICAL_RAW_ALIASES =
 List.concat (List.map (fun sf -> List.concat(List.map (fun nbit ->
   List.map (fun op -> logical_alias sf op nbit) (0--3)) [false;true])) [false;true]);;

(* Each returned original mask has this bitwise meaning, for either width. *)
let LOGICAL_MASK_POSITION = prove
 (`!n (r:6 word) s (m:A word) j.
    decode_bitmask n r s = SOME m ==>
    let width = 2 EXP (6 - word_clz (word_join (word1 n) (word_not s):7 word)) in
    (bit j m <=> j < dimindex(:A) /\ (j + val r) MOD width <= val s MOD width)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[decode_bitmask;LET_DEF;LET_END_DEF] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[BIT_WORD_OF_BITS;IN_ELIM_THM]);;

(* Check the decoded endpoint of every proof against the independently selected
   width/opcode fields and make a changed output opcode a rejecting control. *)
let logical_endpoint sf op nbit right_op th =
  let vars,core = strip_forall(concl th) in
  let _,eq = dest_imp core in
  let a,b = dest_eq eq in
  let decoder = `decode:int32->(armstate->armstate->bool)option` in
  length vars = 5 && hyp th = [] &&
  aconv a (mk_comb(decoder, logical_raw sf op nbit "immr")) &&
  aconv b (mk_comb(decoder, logical_raw sf right_op nbit "immr2"));;

let logical_check_endpoints () =
  if length LOGICAL_RAW_ALIASES <> 16 then failwith "missing whole opcode";
  List.iteri (fun i th ->
    let sf = i >= 8 and nbit = i mod 8 >= 4 and op = i mod 4 in
    if not(logical_endpoint sf op nbit op th) then failwith "wrong decoded endpoint";
    if logical_endpoint sf op nbit ((op+1) mod 4) th then failwith "accepted changed opcode")
    LOGICAL_RAW_ALIASES;;

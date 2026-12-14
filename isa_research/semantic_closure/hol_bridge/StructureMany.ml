(* For the two-, three-, and four-register contiguous LD1/ST1 opcodes,
   an unsigned SIMD register number wraps modulo 32. *)
let CLOSURE_STRUCTURE_NEXT = prove
 (`!d:5 word. !k. word((val d+k) MOD 32):5 word=word_add d (word k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONV_RULE(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV)
    (INST_TYPE [`:5`,`:N`] WORD_MOD_SIZE);WORD_ADD;WORD_VAL]);;
let CLOSURE_STRUCTURE_QDIST = prove
 (`!i j:5 word. ~(i=j) ==> orthogonal_components (QREG' i) (QREG' j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[QREG';QREG;WORD_VAL] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN CONJ_TAC THENL
    [CONV_TAC VALID_COMPONENT_CONV;ASM_SIMP_TAC[ORTHOGONAL_COMPONENTS_ELEMENT]]);;
let CLOSURE_STRUCTURE_DDIST = prove
 (`!i j:5 word. ~(i=j) ==> orthogonal_components (DREG' i) (DREG' j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[DREG';DREG;GSYM QREG'] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_RIGHT THEN ASM_SIMP_TAC[CLOSURE_STRUCTURE_QDIST]);;
let CLOSURE_STRUCTURE_QNE = prove
 (`!i j:5 word. ~(i=j) ==> ~(QREG' i=QREG' j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `orthogonal_components (QREG' i) (QREG' i)` MP_TAC THENL
    [ASM_MESON_TAC[CLOSURE_STRUCTURE_QDIST];REWRITE_TAC[orthogonal_components] THEN
     DISCH_THEN(fun h -> let z=el 1 (CONJUNCTS h) in
       MP_TAC(SPECL [`word 0:int128`;`s:armstate`] z) THEN MP_TAC(SPECL [`word 1:int128`;`s:armstate`] z)) THEN
     REWRITE_TAC[QREG';QREG;WORD_VAL] THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
     MESON_TAC[WORD_ARITH `~(word 0:int128=word 1)`]]);;

let closure_struct_op k = if k=2 then 10 else if k=3 then 6 else if k=4 then 2 else failwith "invalid contiguous count";;
let closure_struct_ix i = if i=0 then "d" else Printf.sprintf "(word_add (d:5 word) (word %d))" i;;
let closure_struct_many_raw q k ld post =
  let fixed = 0x0c000000 lor ((closure_struct_op k) lsl 12) lor (if q then 0x40000000 else 0) lor
       (if ld then 0x400000 else 0) lor (if post then 0x800000 else 0) in
  let raw = parse_term(Printf.sprintf
    "word (%d + %sval(z:2 word) * 1024 + val(n:5 word) * 32 + val(d:5 word)):int32"
    fixed (if post then "val(m:5 word) * 65536 + " else "")) in
  let leaf = hd(snd(snd(get_dt (Array.init 32 (fun i -> Some(fixed land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let pat = DISCH_ALL(REWRITE_RULE[arm_ldstp_2q;arm_ldstp_3q;arm_ldstp_3d;arm_ldstp_4q;arm_ldstp_4d;
    LET_DEF;LET_END_DEF;CLOSURE_STRUCTURE_NEXT] (INST
    [(if ld then `T` else `F`),`is_ld:bool`;`z:2 word`,`size:2 word`;`n:5 word`,`Rn:5 word`;
     `d:5 word`,`Rt:5 word`;`m:5 word`,`Rm:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let off = if post then Printf.sprintf "(if val(m:5 word)=31 then Postimmediate_Offset(word %d) else Postreg_Offset(XREG' m))"
                             (k*(if q then 16 else 8)) else "No_Offset" in
  let regs = String.concat " " (List.init k (fun i -> Printf.sprintf "(%s %s)" (if q then "QREG'" else "DREG'") (closure_struct_ix i))) in
  let target = parse_term(Printf.sprintf "SOME (arm_%sP%s %s (XREG_SP n) %s)" (if ld then "LD" else "ST")
    (if k=2 then "" else string_of_int k) regs off) in
  let th=prove(mk_eq(mk_comb(`decode`,raw),target),MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_struct_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_struct_vars th;;

let closure_struct_ne i j =
  WORD_ARITH(parse_term (Printf.sprintf "~(%s:5 word=%s)" (closure_struct_ix i) (closure_struct_ix j)));;
let closure_struct_orth k =
  List.concat(List.init k (fun i -> List.concat(List.init (k-i-1) (fun n ->
    let j=i+n+1 in let dif=closure_struct_ne i j in
    List.map (fun rule -> MATCH_MP rule dif) [CLOSURE_STRUCTURE_QNE;CLOSURE_STRUCTURE_QDIST;CLOSURE_STRUCTURE_DDIST]))));;

let CLOSURE_STRUCTURE_TEST = prove
 (`!p (f:A->B->C) g a b. (if p then f else g) a b=if p then f a b else g a b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let closure_struct_many_full q k ld wb =
  let raw=MATCH_MP ISA_FETCH_SOME (SPECL closure_struct_vars (closure_struct_many_raw q k ld wb)) in
  let normalized=REWRITE_RULE ((closure_struct_orth k) @
    [arm_LDP;arm_STP;arm_LDP3;arm_STP3;arm_LDP4;arm_STP4;LET_DEF;LET_END_DEF;CLOSURE_STRUCTURE_OFF;no_offset;
     offset_writesback;offset_address;offset_writeback;CLOSURE_STRUCTURE_QORTH;CLOSURE_STRUCTURE_DORTH;
     CLOSURE_XREG_SP_EQ;CLOSURE_ALIGN16_COORD;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_READ_REG_WPC;
     ISA_XREG_READ_PC;CLOSURE_BYTES64_EQ;CLOSURE_STRUCTURE_BYTES128;DIMINDEX_64;DIMINDEX_128;DREG';DREG;QREG';QREG;
     WORD_VAL;READ_ZEROTOP_64;WRITE_ZEROTOP_64;WORD_ADD_0;XREG_SP]) raw in
  let normalized=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) normalized in
  let witness=REWRITE_RULE[CLOSURE_STRUCTURE_TEST;SEQ;assign;ASSIGNS_THM;WRITE_ENTIRETY;UNWIND_THM2;UNWIND_THM1] normalized in
  let witness=CONV_RULE(DEPTH_CONV UNWIND_CONV) witness in
  let cert=REWRITE_RULE[WRITE_ZEROTOP_64;READ_ZEROTOP_64;WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;
    CLOSURE_NARROW_RECORD_WRITES;CLOSURE_STRUCTURE_VRECORD;armstate_COMPONENTS;READ_ELEMENT] witness in
  closure_fetched_total closure_struct_vars (GENL closure_struct_vars cert);;

let closure_struct_many_roots = List.concat_map (fun (q,k) -> List.concat_map (fun ld -> List.map (fun wb ->
  "v"^string_of_int k^(if q then "Q" else "D")^(if ld then "load" else "store")^(if wb then "Post" else "Base"),
  closure_struct_many_full q k ld wb) [false;true]) [false;true]) [true,2;false,3;true,3;false,4;true,4];;

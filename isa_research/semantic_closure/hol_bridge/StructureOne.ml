(* Actual single-register LD1/ST1 has four independent physical inputs.
   The no-offset form fixes its Rm bits to zero. *)
let closure_struct_vars = [`n:5 word`;`m:5 word`;`z:2 word`;`d:5 word`];;
let closure_struct_one_raw q ld post =
  let fixed = 0x0c007000 lor (if q then 0x40000000 else 0) lor
       (if ld then 0x400000 else 0) lor (if post then 0x800000 else 0) in
  let raw = parse_term(Printf.sprintf
    "word (%d + %sval(z:2 word) * 1024 + val(n:5 word) * 32 + val(d:5 word)):int32"
    fixed (if post then "val(m:5 word) * 65536 + " else "")) in
  let leaf = hd(snd(snd(get_dt (Array.init 32 (fun i -> Some(fixed land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let pat = DISCH_ALL(REWRITE_RULE[arm_ldst_d;arm_ldst_q] (INST
    [(if ld then `T` else `F`),`is_ld:bool`;`z:2 word`,`size:2 word`;`n:5 word`,`Rn:5 word`;
     `d:5 word`,`Rt:5 word`;`m:5 word`,`Rm:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let off = if post then Printf.sprintf "(if val(m:5 word)=31 then Postimmediate_Offset(word %d) else Postreg_Offset(XREG' m))"
                             (if q then 16 else 8) else "No_Offset" in
  let target = parse_term(Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) %s)" (if ld then "LDR" else "STR")
    (if q then "QREG'" else "DREG'") off) in
  let th=prove(mk_eq(mk_comb(`decode`,raw),target),MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_struct_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_struct_vars th;;

let CLOSURE_STRUCTURE_QORTH = prove
 (`!d n:5 word. orthogonal_components (QREG' d) (XREG_SP n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QREG';QREG;XREG_SP;WORD_VAL] THEN CONV_TAC ORTHOGONAL_COMPONENTS_CONV);;
let CLOSURE_STRUCTURE_DORTH = prove
 (`!d n:5 word. orthogonal_components (DREG' d) (XREG_SP n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DREG';DREG;GSYM QREG'] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN REWRITE_TAC[CLOSURE_STRUCTURE_QORTH]);;
let CLOSURE_STRUCTURE_VRECORD = prove
 (`!v s. write simdregisters v s = armstate_RECORD (read PC s) (read registers s) v
       (read flags s) (read memory s) (read events s)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN REWRITE_TAC[armstate_COMPONENTS] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]);;
let CLOSURE_STRUCTURE_BYTES128 = prove
 (`!a:int64. (wbytes a:((int64->byte),int128)component)=bytes128 a`,
  REWRITE_TAC[wbytes;bytes128] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

let CLOSURE_STRUCTURE_R31 = prove
 (`!m:5 word. (val m=31) <=> m=word 31`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;
let CLOSURE_STRUCTURE_OFF = prove
 (`!m:5 word. !j:int64. !s.
   offset_address (if val m=31 then Postimmediate_Offset j else Postreg_Offset(XREG' m)) s=word 0 /\
   offset_writesback (if val m=31 then Postimmediate_Offset j else Postreg_Offset(XREG' m)) /\
   offset_writeback (if val m=31 then Postimmediate_Offset j else Postreg_Offset(XREG' m)) s=
      (if m=word 31 then j else read registers s m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_STRUCTURE_R31] THEN ASM_CASES_TAC `m:5 word=word 31` THEN
  ASM_REWRITE_TAC[offset_address;offset_writesback;offset_writeback;CLOSURE_READ_ZR]);;

let closure_struct_one_total q ld post =
  let th=closure_struct_one_raw q ld post in
  let raw=MATCH_MP ISA_FETCH_SOME (SPECL closure_struct_vars th) in
  let out=REWRITE_RULE[CLOSURE_STRUCTURE_OFF;no_offset;READ_ELEMENT;CLOSURE_LDR_ALL;CLOSURE_STR_ALL;LET_DEF;LET_END_DEF;offset_writesback;offset_address;
      offset_writeback;CLOSURE_STRUCTURE_QORTH;CLOSURE_STRUCTURE_DORTH;DIMINDEX_64;CLOSURE_BYTES64_EQ;
      CLOSURE_STRUCTURE_BYTES128;CLOSURE_XREG_SP_EQ;CLOSURE_ALIGN16_COORD;CLOSURE_READ_BASE;CLOSURE_READ_ZR;
      CLOSURE_READ_REG_WPC;ISA_XREG_READ_PC;DREG';DREG;QREG';QREG;WORD_VAL;READ_ZEROTOP_64;WRITE_ZEROTOP_64;
      WORD_ADD_0;XREG_SP] raw in
  let out=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV DIMINDEX_CONV THENC DEPTH_CONV NUM_RED_CONV) out in
  let cert=REWRITE_RULE[WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;CLOSURE_NARROW_RECORD_WRITES;
      CLOSURE_STRUCTURE_VRECORD;armstate_COMPONENTS;READ_ELEMENT] out in
  closure_fetched_total closure_struct_vars (GENL closure_struct_vars cert);;


let closure_struct_one_roots = List.concat_map (fun q -> List.concat_map (fun ld -> List.map (fun wb ->
  "v1"^(if q then "Q" else "D")^(if ld then "load" else "store")^(if wb then "Post" else "Base"),
  closure_struct_one_total q ld wb) [false;true]) [false;true]) [false;true];;

let closure_structure_mem_port tag bits bytes wordtype =
  let write_text = Printf.sprintf
   "!a:int64. !v:%s. !m:int64->byte. !q. write (bytes%d a) v m q = if val(word_sub q a)<%d then word(limb 8 (val v) (val(word_sub q a))) else m q"
   wordtype bits bytes in
  let read = Printf.sprintf
    "!a:int64. !m:int64->byte. val(read(bytes%d a) m) = nsum {i | i<%d} (\\i. 2 EXP (8*i)*val(m(word_add a (word i))))"
    bits bytes in
  let split = if bits=64 then CLOSURE_BYTES64_EQ else CLOSURE_STRUCTURE_BYTES128 in
  let readTh = prove(parse_term read,REPEAT GEN_TAC THEN REWRITE_TAC[GSYM split;VAL_READ_WBYTES;READ_BYTES;
     DIMINDEX_64;DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  let span = if bits=64 then bytes64 else bytes128 in
  let writeTh = prove(parse_term write_text,REWRITE_TAC[span;WRITE_BYTES;asword;through;write;WRITE_COMPONENT_COMPOSE]) in
  tag,(readTh,writeTh);;
let closure_structure_mem_ports =
  [closure_structure_mem_port "D" 64 8 "int64";closure_structure_mem_port "Q" 128 16 "int128"];;

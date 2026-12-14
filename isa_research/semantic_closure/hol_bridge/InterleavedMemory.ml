(* Here the original size is a fixed selector, while all register numbers
   are universal. The 64-bit size=3 encodings decode to NONE in both ISAs. *)
let closure_ilv_raw q k z ld wb =
  let fixed=0x0c000000 lor ((if k=2 then 8 else 4) lsl 12) lor (z lsl 10) lor
    (if q then 0x40000000 else 0) lor (if ld then 0x400000 else 0) lor
    (if wb then 0x800000 lor (if k=2 then 31 lsl 16 else 0) else 0) in
  let raw=parse_term(Printf.sprintf "word(%d + %sval(n:5 word)*32+val(d:5 word)):int32"
    fixed (if wb && k=3 then "val(m:5 word)*65536 + " else "")) in
  let leaf=hd(snd(snd(get_dt(Array.init 32 (fun i->Some(fixed land (1 lsl i)<>0))) (Lazy.force isa_add_pos)))) in
  let l=if ld then `T` else `F` and wide=if q then `T` else `F` in
  let pat=DISCH_ALL(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
    (REWRITE_RULE[arm_ldst2;arm_ldst3;LET_DEF;LET_END_DEF;CLOSURE_STRUCTURE_NEXT]
     (INST [l,`is_ld:bool`;wide,`q:bool`;parse_term(Printf.sprintf "word %d:2 word" z),`size:2 word`;
       `n:5 word`,`Rn:5 word`;`m:5 word`,`Rm:5 word`;`d:5 word`,`Rt:5 word`]
       (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf))))) in
  let regs=List.init k (fun i -> "(QREG' "^closure_struct_ix i^")") in
  let bytes=k*(if q then 16 else 8) in
  let off=if not wb then "No_Offset" else if k=2 then Printf.sprintf "(Postimmediate_Offset (word %d))" bytes
     else Printf.sprintf "(if val(m:5 word)=31 then Postimmediate_Offset(word %d) else Postreg_Offset(XREG' m))" bytes in
  let tgt=if (not q) && z=3 then "NONE:(armstate->armstate->bool)option" else
    Printf.sprintf "SOME(arm_%s%d %s (XREG_SP n) %s %d %d)" (if ld then "LD" else "ST") k
     (if k=2 then String.concat " " regs else "["^String.concat ";" regs^"]") off (if q then 128 else 64) (8 lsl z) in
  let th=prove(mk_eq(mk_comb(`decode`,raw),parse_term tgt),MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_struct_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_struct_vars th;;

let CLOSURE_ILV_PAIR_WRITE_SPLIT = prove
 (`(!m (a:A word) (v:128 word) (s:S). valid_component m ==>
       write (m :> wbytes a) v s =
       write (m :> bytes64 a) (word_subword v (0,64))
         (write (m :> bytes64 (word_add a (word 8))) (word_subword v (64,64)) s)) /\
   (!m (a:A word) (v:256 word) (s:S). valid_component m ==>
       write (m :> wbytes a) v s =
       write (m :> bytes128 a) (word_subword v (0,128))
         (write (m :> bytes128 (word_add a (word 16))) (word_subword v (128,128)) s))`,
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE;valid_component] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[bytes128;bytes64;wbytes;WRITE_COMPONENT_COMPOSE;asword;through;read;write] THEN
  REWRITE_TAC[GSYM WRITE_BYTES_COMBINE;ARITH_ADD;ARITH_SUC] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_DIV_CONV)) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[VAL_BOUND_64;VAL_BOUND_128;MOD_LT] THEN CONV_TAC WORD_BLAST);;

let CLOSURE_ILV_BYTES256 = prove
 (`!a:int64. (wbytes a:((int64->byte),256 word)component)=bytes256 a`,
  REWRITE_TAC[wbytes;bytes256] THEN CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

let closure_shuffle_cached =
  let table=Hashtbl.create 101 in fun q k e ld p ->
    let key=q,k,e,ld,p in try Hashtbl.find table key with Not_found ->
      let th=closure_shuffle_rule q k e ld p in Hashtbl.add table key th;th;;

let closure_ilv_full q k z ld wb =
  let raw=MATCH_MP ISA_FETCH_SOME (SPECL closure_struct_vars (closure_ilv_raw q k z ld wb)) in
  let th=REWRITE_RULE[arm_LD2;arm_ST2;arm_LD3_ALT;arm_ST3;LET_DEF;LET_END_DEF;CLOSURE_STRUCTURE_OFF;no_offset;
     offset_writesback;offset_address;offset_writeback;CLOSURE_STRUCTURE_QORTH;CLOSURE_XREG_SP_EQ;
     CLOSURE_ALIGN16_COORD;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_READ_REG_WPC;ISA_XREG_READ_PC;WORD_ADD_0] raw in
  let th=CONV_RULE(DEPTH_CONV NUM_RED_CONV) th in
  let th=REWRITE_RULE[CLOSURE_STRUCTURE_TEST;SEQ;assign;ASSIGNS_THM;WRITE_ENTIRETY;UNWIND_THM2;UNWIND_THM1] th in
  let th=CONV_RULE(DEPTH_CONV UNWIND_CONV) th in
  let split=if q then CONJUNCT2 else CONJUNCT1 in
  let wr=ISPEC `memory` (split (if k=2 then CLOSURE_ILV_PAIR_WRITE_SPLIT else WRITE_MEMORY_TRIPLES_SPLIT)) in
  let th=if ld then if k=2 then
      REWRITE_RULE[if q then CLOSURE_ILV_BYTES256 else CLOSURE_STRUCTURE_BYTES128;
         el (if q then 0 else 1) (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] th else th
    else REWRITE_RULE[SIMP_RULE[VALID_COMPONENT_CONV `valid_component memory`] wr] th in
  let th=REWRITE_RULE[QREG';QREG;XREG_SP;WORD_VAL] th in
  let th=CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) th in
  let th=REWRITE_RULE[WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;CLOSURE_NARROW_RECORD_WRITES;
    CLOSURE_STRUCTURE_VRECORD;armstate_COMPONENTS;READ_ELEMENT] th in
  let rs=List.init k (closure_shuffle_cached q k (8 lsl z) ld) in
  let cert=REWRITE_RULE rs th in
  closure_fetched_total closure_struct_vars (GENL closure_struct_vars cert);;

let closure_ilv_bad k ld wb =
  let s=`s:armstate` and t=`t:armstate` in
  let encoded=SPECL closure_struct_vars (closure_ilv_raw false k 3 ld wb) in
  let raw=rand(lhs(concl encoded)) in
  let bytes=SPECL [s;`read PC s`;raw] CLOSURE_FETCH32_BYTES in
  let pc,data=dest_conj(rhs(concl bytes)) in
  let no=SPECL [s;t] (MATCH_MP ISA_FETCH_NONE encoded) in
  let goal=list_mk_forall(closure_struct_vars@[s;t],mk_imp(data,mk_eq(`arm s t`,`F`))) in
  prove(goal,REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC pc THENL
    [MP_TAC no THEN ASM_REWRITE_TAC[bytes];MP_TAC(SPECL [s;t] CLOSURE_FETCH_MISALIGNED) THEN ASM_REWRITE_TAC[DIVIDES_MOD]]);;

let closure_ilv_roots () = List.concat_map(fun(k,q,wb) -> List.concat_map(fun z->List.map (fun ld->
    let tag=Printf.sprintf "il%d%s%s%d%s" k (if q then "Q" else "D") (if wb then "Post" else "Base") z (if ld then "Load" else "Store") in
    tag,(if z=3 && not q then closure_ilv_bad k ld wb else closure_ilv_full q k z ld wb)) [false;true]) [0;1;2;3])
  [2,false,false;2,false,true;2,true,false;2,true,true;3,false,true;3,true,true];;

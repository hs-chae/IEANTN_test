(* Four neighboring original leaves: unsigned/signed byte and halfword with
   unsigned imm12. On the signed leaves the opcode bit selects W32 vs X64. *)
let closure_narrow_info half signed control =
  let w = if half then "H" else "B" in
  let opcode = if signed then "LDRS"^w else (if control then "LDR"^w else "STR"^w) in
  let base = (if half then 0x79000000 else 0x39000000) +
    (if signed then 0x800000 else 0) + (if control then 0x400000 else 0) in
  let load = signed || control in
  let narrow_reg = not signed || control in
  base,opcode,load,narrow_reg;;

let closure_narrow_raw half signed control =
  let base,op,_,narrow_reg = closure_narrow_info half signed control in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(i:12 word) * 1024 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let bit = if control then `T` else `F` in
  let field = if signed then `w:bool` else `ld:bool` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldstb;arm_ldsth;arm_ldrsb;arm_ldrsh] (INST
    [bit,field;`i:12 word`,`imm12:12 word`;`n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`]
    (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (Immediate_Offset (%s)))"
    op (if narrow_reg then "WREG'" else "XREG'") (if half then "word (2 * val(i:12 word))" else "word_zx (i:12 word)")) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY (fun v -> SPEC_TAC(v,v)) closure_imem_vars THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL closure_imem_vars th;;

let closure_narrow_action half signed control =
  let _,op,load,narrow_reg = closure_narrow_info half signed control in
  let sz = if half then 2 else 1 in
  let component = if half then "bytes16" else "bytes8" in
  let goal = Printf.sprintf
    "!rt:(armstate,%s)component. !rn off s t. arm_%s rt rn off s t <=>
     let base = read rn s in let a = word_add base (offset_address off s) in
     let wb = offset_writesback off in
     if (rn=SP ==> aligned 16 base) /\\ (wb ==> orthogonal_components rt rn)
     then let first = write (%s) (%s) s in
          let noted = write events (CONS (%s (a,%d)) (read events s)) first in
          (if wb then write rn (word_add base (offset_writeback off s)) noted else noted) = t
     else T" (if narrow_reg then "int32" else "int64") op
     (if load then "rt" else "memory :> "^component^" a")
     (if load then (if signed then "word_sx" else "word_zx")^" (read (memory :> "^component^" a) s)"
      else "word_zx (read rt s)")
     (if load then "EventLoad" else "EventStore") sz in
  prove(parse_term goal, REPEAT GEN_TAC THEN REWRITE_TAC[arm_LDRB;arm_STRB;arm_LDRH;arm_STRH;
    arm_LDRSB;arm_LDRSH;LET_DEF;LET_END_DEF] THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SEQ;assign;ASSIGNS_THM;WRITE_ENTIRETY;EXISTS_REFL] THEN ASM_MESON_TAC[]);;

let closure_narrow_full half signed control =
  let raw = closure_narrow_raw half signed control in
  let action = closure_narrow_action half signed control in
  let out = MATCH_MP ISA_FETCH_SOME (SPECL closure_imem_vars raw) in
  let out = REWRITE_RULE[action;LET_DEF;LET_END_DEF;offset_address;offset_writesback;
    CLOSURE_XREG_SP_EQ;CLOSURE_READ_REG_WPC;CLOSURE_WREG_X;READ_ZEROTOP_32;WRITE_ZEROTOP_32;
    ISA_XREG_READ_PC;CLOSURE_ALIGN16_COORD;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_RD_WRITE_REGS] out in
  GENL closure_imem_vars (CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out);;


let CLOSURE_NARROW_RECORD_WRITES = prove
 (`(!p s. write PC p s=armstate_RECORD p (read registers s) (read simdregisters s) (read flags s) (read memory s) (read events s)) /\
   (!r s. write registers r s=armstate_RECORD (read PC s) r (read simdregisters s) (read flags s) (read memory s) (read events s)) /\
   (!m s. write memory m s=armstate_RECORD (read PC s) (read registers s) (read simdregisters s) (read flags s) m (read events s)) /\
   (!e s. write events e s=armstate_RECORD (read PC s) (read registers s) (read simdregisters s) (read flags s) (read memory s) e)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  REWRITE_TAC[armstate_COMPONENTS] THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[]);;

let closure_narrow_total half signed control =
  let raw = closure_narrow_full half signed control in
  let cert = REWRITE_RULE[WRITE_COMPONENT_COMPOSE;READ_COMPONENT_COMPOSE;
    CLOSURE_NARROW_RECORD_WRITES;armstate_COMPONENTS] raw in
  closure_fetched_total closure_imem_vars cert;;

let CLOSURE_NARROW_BSTORE = closure_narrow_total false false false;;
let CLOSURE_NARROW_BLOAD = closure_narrow_total false false true;;
let CLOSURE_NARROW_SB64 = closure_narrow_total false true false;;
let CLOSURE_NARROW_SB32 = closure_narrow_total false true true;;
let CLOSURE_NARROW_HSTORE = closure_narrow_total true false false;;
let CLOSURE_NARROW_HLOAD = closure_narrow_total true false true;;
let CLOSURE_NARROW_SH64 = closure_narrow_total true true false;;
let CLOSURE_NARROW_SH32 = closure_narrow_total true true true;;

let closure_narrow_roots = ["bnStore",CLOSURE_NARROW_BSTORE;"bnLoad",CLOSURE_NARROW_BLOAD;
  "bsX",CLOSURE_NARROW_SB64;"bsW",CLOSURE_NARROW_SB32;
  "hnStore",CLOSURE_NARROW_HSTORE;"hnLoad",CLOSURE_NARROW_HLOAD;
  "hsX",CLOSURE_NARROW_SH64;"hsW",CLOSURE_NARROW_SH32];;

let CLOSURE_NARROW_READ8 = prove
 (`!a:int64. !m:int64->byte. read (bytes8 a) m=m a`,
  REWRITE_TAC[BYTES8_ELEMENT;READ_ELEMENT]);;

let CLOSURE_NARROW_WRITE8 = prove
 (`!a:int64. !v:byte. !m:int64->byte. !q. write (bytes8 a) v m q=if q=a then v else m q`,
  REWRITE_TAC[BYTES8_ELEMENT;element;write]);;

let CLOSURE_NARROW_READ16 = prove
 (`!a:int64. !m:int64->byte. read (bytes16 a) m =
     word_join (m (word_add a (word 1))) (m a):int16`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPECL [`entirety:((int64->byte),(int64->byte))component`;`a:int64`;`m:int64->byte`]
    (last(CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
  REWRITE_TAC[COMPOSE_ENTIRETY;CLOSURE_NARROW_READ8]);;

let CLOSURE_NARROW_WRITE16 = prove
 (`!a:int64. !v:int16. !m:int64->byte. !q.
    write (bytes16 a) v m q=
     if val(word_sub q a)<2 then word(limb 8 (val v) (val(word_sub q a))) else m q`,
  REWRITE_TAC[bytes16;WRITE_BYTES;asword;through;write;WRITE_COMPONENT_COMPOSE]);;

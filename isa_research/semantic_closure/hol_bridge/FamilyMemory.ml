(* Symbolic bit-pattern derivation from native SB's actual decoder tree. *)
let closure_regmem_decode_width wide load shifted =
  let base = (if wide then 0xf8206800 else 0xb8206800) + (if load then 0x400000 else 0) + (if shifted then 4096 else 0) in
  let raw = parse_term (Printf.sprintf
    "word (%d + val(m:5 word) * 65536 + val(n:5 word) * 32 + val(d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0)))
    (Lazy.force isa_add_pos)))) in
  let b x = if x then `T` else `F` in
  let pat = DISCH_ALL (REWRITE_RULE[arm_ldst] (INST
    [b wide,`x:bool`;b load,`ld:bool`;b shifted,`S:bool`;`m:5 word`,`Rm:5 word`;
     `n:5 word`,`Rn:5 word`;`d:5 word`,`Rt:5 word`] (TRANS (SPEC raw decode) (INST [raw,isa_var] leaf)))) in
  let target = parse_term (Printf.sprintf "SOME (arm_%s (%s d) (XREG_SP n) (%s))"
    (if load then "LDR" else "STR") (if wide then "XREG'" else "WREG'")
    (if shifted then Printf.sprintf "Shiftreg_Offset (XREG' m) %d" (if wide then 3 else 2) else "Register_Offset (XREG' m)")) in
  let th = prove(mk_eq(mk_comb(`decode`,raw),target), MATCH_MP_TAC pat THEN
    MAP_EVERY SPEC_TAC [`m:5 word`,`m:5 word`;`d:5 word`,`d:5 word`;`n:5 word`,`n:5 word`] THEN
    REWRITE_TAC[FORALL_VAL_GEN;VAL_WORD;CONSPAT_pat_set;NILPAT_pat_set;word1;bitval] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  GENL [`n:5 word`;`m:5 word`;`d:5 word`] th;;
let closure_regmem_decode = closure_regmem_decode_width true;;
let CLOSURE_FAMILY_STR0_RAW = closure_regmem_decode false false;;
let CLOSURE_FAMILY_STR3_RAW = closure_regmem_decode false true;;
let CLOSURE_FAMILY_LDR0_RAW = closure_regmem_decode true false;;
let CLOSURE_FAMILY_LDR3_RAW = closure_regmem_decode true true;;

let CLOSURE_XREG_SP_EQ = prove
 (`!n:5 word. XREG_SP n = SP <=> n=word 31`,
  GEN_TAC THEN EQ_TAC THENL [
    DISCH_TAC THEN ASM_CASES_TAC `n:5 word=word 31` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
      `\c:(armstate,int64)component. read c
        (armstate_RECORD (word 0) (\r. if r=n then word 1 else word 0)
          (\r. word 0) (word 0) (\a. word 0) [])` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[XREG_SP;SP;READ_COMPONENT_COMPOSE;READ_ELEMENT;armstate_COMPONENTS] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[XREG_SP;SP]]);;

let CLOSURE_XREG_WORD31 = prove
 (`!n:5 word. val n < 31 <=> ~(n = word 31)`,
  GEN_TAC THEN MP_TAC(ISPEC `n:5 word` VAL_BOUND) THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;(DIMINDEX_CONV `dimindex(:5)`)] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let CLOSURE_XREG_FIELD = prove
 (`!n:5 word. XREG' n = if n=word 31 then XZR else registers :> element n`,
  REWRITE_TAC[XREG';XREG;GE;GSYM NOT_LT;CLOSURE_XREG_WORD31;WORD_VAL]);;

let CLOSURE_READ_REG_WPC = prove
 (`!n s pc. read (XREG_SP n) (write PC pc s) = read (XREG_SP n) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[XREG_SP;READ_COMPONENT_COMPOSE] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC);;

let CLOSURE_READY_SP = prove
 (`!s. aligned 16 (read SP s) <=> val(read SP s) MOD 16 = 0`,
  REWRITE_TAC[aligned;DIMINDEX_64;DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let closure_family_full raw =
  let d = SPECL [`n:5 word`;`m:5 word`;`d:5 word`] raw in
  let out = MATCH_MP ISA_FETCH_SOME d in
  let out = REWRITE_RULE[CLOSURE_STR_ALL;CLOSURE_LDR_ALL;LET_DEF;LET_END_DEF;
    offset_address;offset_writeback;offset_writesback;CLOSURE_XREG_SP_EQ;CLOSURE_READ_REG_WPC;
    ISA_XREG_READ_PC;DIMINDEX_64;CLOSURE_BYTES64_EQ] out in
  let out = CONV_RULE(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC DEPTH_CONV NUM_RED_CONV) out in
  GENL [`n:5 word`;`m:5 word`;`d:5 word`] out;;
let CLOSURE_FAMILY_STR0_FULL = closure_family_full CLOSURE_FAMILY_STR0_RAW;;
let CLOSURE_FAMILY_STR3_FULL = closure_family_full CLOSURE_FAMILY_STR3_RAW;;
let CLOSURE_FAMILY_LDR0_FULL = closure_family_full CLOSURE_FAMILY_LDR0_RAW;;
let CLOSURE_FAMILY_LDR3_FULL = closure_family_full CLOSURE_FAMILY_LDR3_RAW;;

let CLOSURE_READ_BASE = prove
 (`!n s. read (XREG_SP n) s = read registers s n`,
  REWRITE_TAC[XREG_SP;READ_COMPONENT_COMPOSE;READ_ELEMENT]);;
let CLOSURE_READ_ZR = prove
 (`!n s. read (XREG' n) s = if n = word 31 then word 0 else read registers s n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_XREG_FIELD] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[XZR;READ_RVALUE;READ_COMPONENT_COMPOSE;READ_ELEMENT]);;

(* Writing the data register has no effect on register 31. This differs from
   reading the base register, whose index 31 denotes the stack pointer. *)
let CLOSURE_RD_WRITE_REGS = prove
 (`!d v s. write (XREG' d) v s =
    write registers (if d=word 31 then read registers s
                     else write (element d) v (read registers s)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_XREG_FIELD] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[XZR;WRITE_RVALUE;WRITE_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]);;

let CLOSURE_ALIGN16_COORD = prove
 (`!p:int64. aligned 16 p <=> val p MOD 16 = 0`,
  REWRITE_TAC[aligned; DIMINDEX_64; DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let closure_family_certificate load shifted full =
  let base = 0xf8206800 + (if load then 0x400000 else 0) + (if shifted then 4096 else 0) in
  let idx = "(if m:5 word=word 31 then word 0 else read registers s m)" in
  let index = if shifted then "(word_shl "^idx^" 3)" else idx in
  let rd = "(if d:5 word=word 31 then word 0 else read registers s d)" in
  let regs = if load then "(if d = word 31 then read registers s else write (element d) v (read registers s))"
             else "read registers s" in
  let constraint_ = if load then "z = read memory s" else "v = "^rd in
  let output = if load then "read memory s" else "z" in
  let guard = "(n:5 word = word 31 ==> val(read registers s n) MOD 16 = 0)" in
  let statement = Printf.sprintf
   "!n m d:5 word. !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%d + val m*65536 + val n*32 + val d):int32))) ==>
     (arm s t <=>
       if %s then ?a p v z.
       closure_move_at (closure_word64_sum (read registers s n) %s)
           (closure_word64_sum (read PC s) (word 4))
           (\\a v z. closure_bus (\\i:3 word. word_add a (word_zx i))
              (\\i:3 word. word(limb 8 (val v) (val i)):byte) (read memory s) (%s) /\\ %s)
           (\\a p v z. armstate_RECORD p (%s) (read simdregisters s) (read flags s) z
             (CONS (%s (a,8)) (read events s))) t a p v z else T)"
       base guard index output constraint_ regs (if load then "EventLoad" else "EventStore") in
  let bus = if load then CLOSURE_LOAD64_BUS else CLOSURE_STORE64_BUS in
  prove(parse_term statement, REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[full;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_ALIGN16_COORD] THEN
    ASM_CASES_TAC (parse_term guard) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[closure_move_at;CLOSURE_SUM_TOTAL;bus;CLOSURE_RD_WRITE_REGS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;
let CLOSURE_FAMILY_STR0_CERT = closure_family_certificate false false CLOSURE_FAMILY_STR0_FULL;;
let CLOSURE_FAMILY_STR3_CERT = closure_family_certificate false true CLOSURE_FAMILY_STR3_FULL;;
let CLOSURE_FAMILY_LDR0_CERT = closure_family_certificate true false CLOSURE_FAMILY_LDR0_FULL;;
let CLOSURE_FAMILY_LDR3_CERT = closure_family_certificate true true CLOSURE_FAMILY_LDR3_FULL;;

let CLOSURE_FETCH32_BYTES = prove
 (`!s p (w:int32). aligned_bytes_loaded s p (bytelist_of_num 4 (val w)) <=>
    val p MOD 4 = 0 /\ read memory s p = word((val w) MOD 256) /\
    read memory s (word_add p (word 1)) = word((val w DIV 256) MOD 256) /\
    read memory s (word_add p (word 2)) = word((val w DIV 65536) MOD 256) /\
    read memory s (word_add p (word 3)) = word((val w DIV 16777216) MOD 256)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;LENGTH_BYTELIST_OF_NUM;
    READ_COMPONENT_COMPOSE;DIVIDES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `4=SUC(SUC(SUC(SUC 0)))`; bytelist_clauses;bytelist_of_num;CONS_11;DIV_DIV] THEN
  CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add p (word 1)) (word 1):int64 = word_add p (word 2)`;
              WORD_RULE `word_add (word_add p (word 1)) (word 2):int64 = word_add p (word 3)`;
              WORD_RULE `word_add (word_add p (word 2)) (word 1):int64 = word_add p (word 3)`]);;

let closure_fetched_total vars cert =
  let ct = SPECL (vars @ [`s:armstate`;`t:armstate`]) cert in
  let premise,concl0 = dest_imp(concl ct) in
  let raw = rand(rand(rand premise)) in
  let bt = SPECL [`s:armstate`;`read PC s`;raw] CLOSURE_FETCH32_BYTES in
  let aligned,data = dest_conj(rhs(concl bt)) in
  let act,rhs0 = dest_eq concl0 in
  let goal = list_mk_forall(vars @ [`s:armstate`;`t:armstate`],
                 mk_imp(data,mk_eq(act,mk_conj(aligned,rhs0)))) in
  prove(goal, REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC aligned THEN ASM_REWRITE_TAC[] THENL
    [MP_TAC ct THEN ASM_REWRITE_TAC[bt];
     MP_TAC(SPECL [`s:armstate`;`t:armstate`] CLOSURE_FETCH_MISALIGNED) THEN ASM_REWRITE_TAC[DIVIDES_MOD]]);;
let closure_family_total = closure_fetched_total [`n:5 word`;`m:5 word`;`d:5 word`];;
let CLOSURE_FAMILY_STR0_TOTAL = closure_family_total CLOSURE_FAMILY_STR0_CERT;;
let CLOSURE_FAMILY_STR3_TOTAL = closure_family_total CLOSURE_FAMILY_STR3_CERT;;
let CLOSURE_FAMILY_LDR0_TOTAL = closure_family_total CLOSURE_FAMILY_LDR0_CERT;;
let CLOSURE_FAMILY_LDR3_TOTAL = closure_family_total CLOSURE_FAMILY_LDR3_CERT;;

(* Width-32 uses a four-byte bus and the zero-extending W-register component. *)
let CLOSURE_STORE32_BYTE = prove
 (`!s a b (v:int32).
   read memory (write (memory :> bytes32 a) v s) b =
   (if val(word_sub b a) < 4 then word(limb 8 (val v) (val(word_sub b a)))
    else read memory s b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes32; WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[WRITE_BYTES;asword;through;write]);;

let CLOSURE_LANE4_INDEX = prove
 (`!a:int64. !i:2 word.
    val(word_sub (word_add a (word_zx i)) a) = val i /\ val i < 4`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `i:2 word` VAL_BOUND) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a = x`; VAL_WORD_ZX_GEN;
    DIMINDEX_2; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 4 ==> n < 18446744073709551616`]);;

let CLOSURE_LANE4_COVERS = prove
 (`!a q:int64. val(word_sub q a) < 4 ==>
    ?i:2 word. q = word_add a (word_zx i)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `word(val(word_sub q a:int64)):2 word` THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_2; ARITH_RULE `2 EXP 2 = 4`] THEN
  ASM_SIMP_TAC[MOD_LT; WORD_VAL] THEN CONV_TAC WORD_RULE);;

let CLOSURE_STORE32_BUS = prove
 (`!s a (v:int32) n.
   closure_bus (\i:2 word. word_add a (word_zx i))
               (\i:2 word. word(limb 8 (val v) (val i)):byte)
               (read memory s) n <=>
   n = read memory (write (memory :> bytes32 a) v s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(b ==> p) /\ (p ==> b) ==> (p <=> b)`) THEN
  SUBGOAL_THEN
   `closure_bus (\i:2 word. word_add a (word_zx i))
                (\i:2 word. word(limb 8 (val v) (val i)):byte)
                (read memory s) (read memory (write (memory :> bytes32 a) v s))`
   ASSUME_TAC THENL
    [REWRITE_TAC[closure_bus;CLOSURE_STORE32_BYTE;CLOSURE_LANE4_INDEX] THEN
     REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[CLOSURE_LANE4_COVERS];
     ASM_MESON_TAC[CLOSURE_BUS_UNIQUE]]);;

let CLOSURE_LOAD32_BUS = prove
 (`!s a (v:int32).
   closure_bus (\i:2 word. word_add a (word_zx i))
               (\i:2 word. word(limb 8 (val v) (val i)):byte)
               (read memory s) (read memory s) <=>
   read (memory :> bytes32 a) s = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_STORE32_BUS;READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE]
  THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)
  THEN MP_TAC(ISPEC `a:int64` STRONGLY_VALID_COMPONENT_BYTES32)
  THEN REWRITE_TAC[strongly_valid_component] THEN MESON_TAC[]);;

let CLOSURE_FAMILY_WSTR0_RAW = closure_regmem_decode_width false false false;;
let CLOSURE_FAMILY_WSTR2_RAW = closure_regmem_decode_width false false true;;
let CLOSURE_FAMILY_WLDR0_RAW = closure_regmem_decode_width false true false;;
let CLOSURE_FAMILY_WLDR2_RAW = closure_regmem_decode_width false true true;;

let CLOSURE_BYTES32_EQ = prove
 (`!a:int64. (wbytes a:((int64->byte),int32)component) = bytes32 a`,
  REWRITE_TAC[wbytes;bytes32;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;
let CLOSURE_WREG_X = prove
 (`!d:5 word. WREG' d = XREG' d :> zerotop_32`,
  REWRITE_TAC[WREG';XREG';WREG]);;
let CLOSURE_ZX32_64_32 = prove
 (`!v:int32. word_zx (word_zx v:int64):int32 = v`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;
let closure_family_wfull th =
  REWRITE_RULE[DIMINDEX_32;ARITH_RULE `32 DIV 8 = 4`;CLOSURE_WREG_X;READ_ZEROTOP_32;
    WRITE_ZEROTOP_32;ISA_XREG_READ_PC;CLOSURE_BYTES32_EQ] (closure_family_full th);;
let CLOSURE_FAMILY_WSTR0_FULL = closure_family_wfull CLOSURE_FAMILY_WSTR0_RAW;;
let CLOSURE_FAMILY_WSTR2_FULL = closure_family_wfull CLOSURE_FAMILY_WSTR2_RAW;;
let CLOSURE_FAMILY_WLDR0_FULL = closure_family_wfull CLOSURE_FAMILY_WLDR0_RAW;;
let CLOSURE_FAMILY_WLDR2_FULL = closure_family_wfull CLOSURE_FAMILY_WLDR2_RAW;;

let closure_family_wcertificate load shifted full =
  let base = 0xb8206800 + (if load then 0x400000 else 0) + (if shifted then 4096 else 0) in
  let idx = "(if m:5 word=word 31 then word 0 else read registers s m)" in
  let index = if shifted then "(word_shl "^idx^" 2)" else idx in
  let rd = "(if d:5 word=word 31 then word 0 else read registers s d)" in
  let regs = if load then "(if d = word 31 then read registers s else write (element d) v (read registers s))"
             else "read registers s" in
  let constraint_ = if load then "z = read memory s" else "(word_zx v:int32) = word_zx "^rd in
  let output = if load then "read memory s" else "z" in
  let guard = "(n:5 word = word 31 ==> val(read registers s n) MOD 16 = 0)" in
  let statement = Printf.sprintf
   "!n m d:5 word. !s t. aligned_bytes_loaded s (read PC s)
       (bytelist_of_num 4 (val(word(%d + val m*65536 + val n*32 + val d):int32))) ==>
     (arm s t <=>
       if %s then ?a p (w:int32) z.
       closure_move_at (closure_word64_sum (read registers s n) %s)
           (closure_word64_sum (read PC s) (word 4))
           (\\a v z. closure_bus (\\i:2 word. word_add a (word_zx i))
              (\\i:2 word. word(limb 8 (val(word_zx v:int32)) (val i)):byte) (read memory s) (%s) /\\ %s)
           (\\a p v z. armstate_RECORD p (%s) (read simdregisters s) (read flags s) z
             (CONS (%s (a,4)) (read events s))) t a p (word_zx w) z else T)"
       base guard index output constraint_ regs (if load then "EventLoad" else "EventStore") in
  let bus = if load then CLOSURE_LOAD32_BUS else CLOSURE_STORE32_BUS in
  prove(parse_term statement, REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[full;CLOSURE_READ_BASE;CLOSURE_READ_ZR;CLOSURE_ALIGN16_COORD] THEN
    ASM_CASES_TAC (parse_term guard) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[closure_move_at;CLOSURE_ZX32_64_32;CLOSURE_SUM_TOTAL;bus;CLOSURE_RD_WRITE_REGS] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
    REWRITE_TAC[armstate_COMPONENTS;WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;
let CLOSURE_FAMILY_WSTR0_CERT = closure_family_wcertificate false false CLOSURE_FAMILY_WSTR0_FULL;;
let CLOSURE_FAMILY_WSTR2_CERT = closure_family_wcertificate false true CLOSURE_FAMILY_WSTR2_FULL;;
let CLOSURE_FAMILY_WLDR0_CERT = closure_family_wcertificate true false CLOSURE_FAMILY_WLDR0_FULL;;
let CLOSURE_FAMILY_WLDR2_CERT = closure_family_wcertificate true true CLOSURE_FAMILY_WLDR2_FULL;;

let CLOSURE_FAMILY_WSTR0_TOTAL = closure_family_total CLOSURE_FAMILY_WSTR0_CERT;;
let CLOSURE_FAMILY_WSTR2_TOTAL = closure_family_total CLOSURE_FAMILY_WSTR2_CERT;;
let CLOSURE_FAMILY_WLDR0_TOTAL = closure_family_total CLOSURE_FAMILY_WLDR0_CERT;;
let CLOSURE_FAMILY_WLDR2_TOTAL = closure_family_total CLOSURE_FAMILY_WLDR2_CERT;;

let CLOSURE_SCALE2 = prove
 (`!i:int64. val(word_shl i 2) = (val i * 4) MOD 18446744073709551616`,
  REWRITE_TAC[VAL_WORD_SHL;DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_AC]);;
let CLOSURE_PORT4_COORDINATES = prove
 (`!a:int64. !v:int32. !i:2 word.
   val(word_add a (word_zx i)) = (val a + val i) MOD 18446744073709551616 /\
   val(word(limb 8 (val v) (val i)):byte) = (val v DIV 2 EXP (8 * val i)) MOD 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD;VAL_WORD_ZX_GEN;VAL_WORD;limb;DIMINDEX_64;DIMINDEX_8] THEN
  MP_TAC(ISPEC `i:2 word` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 4 ==> n < 18446744073709551616`;MOD_MOD_REFL]);;

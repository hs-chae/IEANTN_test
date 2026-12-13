(* Coordinates for the actual address and byte ports of CLOSURE_STORE64_BUS.
   The display uses the naturals of the original HOL kernel. *)
let CLOSURE_PORT_COORDINATES = prove
 (`!a:int64. !v:int64. !i:3 word.
   val(word_add a (word_zx i)) = (val a + val i) MOD 18446744073709551616 /\
   val(word(limb 8 (val v) (val i)):byte) =
      (val v DIV 2 EXP (8 * val i)) MOD 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_GEN;VAL_WORD;limb;
    DIMINDEX_64;DIMINDEX_8] THEN
  MP_TAC(ISPEC `i:3 word` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_3] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 8 ==> n < 18446744073709551616`; MOD_MOD_REFL]);;

let closure_word_coords size =
  let goal = parse_term (Printf.sprintf
    "(!w:%d word. word(val w) = w) /\\ (!n. n < 2 EXP %d ==> val(word n:%d word) = n)"
    size size size) in
  prove(goal, REWRITE_TAC[WORD_VAL;VAL_WORD] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV)
              THEN SIMP_TAC[MOD_LT]);;
let CLOSURE_WORD_COORDINATES = List.map closure_word_coords [3;8;64];;

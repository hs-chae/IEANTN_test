(* A transfer on an arbitrary indexed family of lanes, observing the entire
   address space. The specification itself contains only simple types, lambda
   and definable HOL logic. It is also meaningful for aliased address maps. *)
let closure_bus = new_definition
 `closure_bus (addresses:I->A) (values:I->B) (m:A->B) n <=>
   (!i. n (addresses i) = values i) /\
   (!q. (!i. ~(q = addresses i)) ==> n q = m q)`;;

let CLOSURE_BUS_UNIQUE = prove
 (`!addresses:I->A. !values:I->B. !m n z.
   closure_bus addresses values m n /\ closure_bus addresses values m z ==> n = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closure_bus; FUN_EQ_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `q:A` THEN ASM_CASES_TAC `?i:I. q = (addresses:I->A) i` THENL
    [FIRST_X_ASSUM(X_CHOOSE_THEN `i:I` SUBST1_TAC) THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN ASM_MESON_TAC[]]);;

let CLOSURE_LANE_INDEX = prove
 (`!a:int64. !i:3 word.
    val(word_sub (word_add a (word_zx i)) a) = val i /\ val i < 8`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `i:3 word` VAL_BOUND) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a x) a = x`; VAL_WORD_ZX_GEN;
    DIMINDEX_3; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 8 ==> n < 18446744073709551616`]);;

let CLOSURE_LANE_COVERS = prove
 (`!a q:int64. val(word_sub q a) < 8 ==>
    ?i:3 word. q = word_add a (word_zx i)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `word(val(word_sub q a:int64)):3 word` THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_3; ARITH_RULE `2 EXP 3 = 8`] THEN
  ASM_SIMP_TAC[MOD_LT; WORD_VAL] THEN CONV_TAC WORD_RULE);;

let CLOSURE_STORE64_BUS = prove
 (`!s a (v:int64) n.
   closure_bus (\i:3 word. word_add a (word_zx i))
               (\i:3 word. word(limb 8 (val v) (val i)):byte)
               (read memory s) n <=>
   n = read memory (write (memory :> bytes64 a) v s)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(b ==> p) /\ (p ==> b) ==> (p <=> b)`) THEN
  SUBGOAL_THEN
   `closure_bus (\i:3 word. word_add a (word_zx i))
                (\i:3 word. word(limb 8 (val v) (val i)):byte)
                (read memory s) (read memory (write (memory :> bytes64 a) v s))`
   ASSUME_TAC THENL
    [REWRITE_TAC[closure_bus;CLOSURE_STORE_BYTE;CLOSURE_LANE_INDEX] THEN
     REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[CLOSURE_LANE_COVERS];
     ASM_MESON_TAC[CLOSURE_BUS_UNIQUE]]);;

let CLOSURE_LOAD64_BUS = prove
 (`!s a (v:int64).
   closure_bus (\i:3 word. word_add a (word_zx i))
               (\i:3 word. word(limb 8 (val v) (val i)):byte)
               (read memory s) (read memory s) <=>
   read (memory :> bytes64 a) s = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_STORE64_BUS;READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE]
  THEN CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV)
  THEN MP_TAC(ISPEC `a:int64` STRONGLY_VALID_COMPONENT_BYTES64)
  THEN REWRITE_TAC[strongly_valid_component] THEN MESON_TAC[]);;

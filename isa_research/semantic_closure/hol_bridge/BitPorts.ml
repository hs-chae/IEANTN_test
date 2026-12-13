(* A bit vector is observed as the complete Boolean truth table indexed by
   three or six binary digits. These types contain only HOL bool and arrows. *)
let closure_index3 = new_definition
 `closure_index3 x y z = 4 * bitval x + 2 * bitval y + bitval z`;;
let closure_index6 = new_definition
 `closure_index6 a b c x y z = 8 * closure_index3 a b c + closure_index3 x y z`;;

let closure_bool_table =
  REWRITE_TAC[FORALL_BOOL_THM;closure_index3;BITVAL_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let CLOSURE_INDEX3_BOUND = prove
 (`!x y z. closure_index3 x y z < 8`,closure_bool_table);;
let CLOSURE_INDEX3_INJ = prove
 (`!x y z a b c. closure_index3 x y z = closure_index3 a b c <=>
                   (x <=> a) /\ (y <=> b) /\ (z <=> c)`,closure_bool_table);;
let CLOSURE_INDEX3_ONTO = prove
 (`!n. n < 8 ==> ?x y z. closure_index3 x y z = n`,
  REWRITE_TAC[EXISTS_BOOL_THM;closure_index3;BITVAL_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let CLOSURE_INDEX6_BOUND = prove
 (`!a b c x y z. closure_index6 a b c x y z < 64`,
  REWRITE_TAC[closure_index6] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:bool`;`b:bool`;`c:bool`] CLOSURE_INDEX3_BOUND) THEN
  MP_TAC(SPECL [`x:bool`;`y:bool`;`z:bool`] CLOSURE_INDEX3_BOUND) THEN ARITH_TAC);;
let CLOSURE_INDEX6_INJ = prove
 (`!a b c x y z d e f u v w.
    closure_index6 a b c x y z = closure_index6 d e f u v w <=>
    (a <=> d) /\ (b <=> e) /\ (c <=> f) /\
    (x <=> u) /\ (y <=> v) /\ (z <=> w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closure_index6] THEN
  SUBGOAL_THEN `!a b c d. b < 8 /\ d < 8 ==>
     (8 * a + b = 8 * c + d <=> a = c /\ b = d)` MP_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> MP_TAC(AP_TERM `\n. n DIV 8` th) THEN
                          MP_TAC(AP_TERM `\n. n MOD 8` th)) THEN
      ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ARITH_EQ;ADD_CLAUSES];
      MESON_TAC[]];
    DISCH_THEN(fun th -> SIMP_TAC[th;CLOSURE_INDEX3_BOUND;CLOSURE_INDEX3_INJ]) THEN
    CONV_TAC TAUT]);;
let CLOSURE_INDEX6_ONTO = prove
 (`!n. n < 64 ==> ?a b c x y z. closure_index6 a b c x y z = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n DIV 8 < 8 /\ n MOD 8 < 8` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `n DIV 8` CLOSURE_INDEX3_ONTO) THEN
  MP_TAC(SPEC `n MOD 8` CLOSURE_INDEX3_ONTO) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[closure_index6] THEN
  ASM_MESON_TAC[ARITH_RULE `8 * (n DIV 8) + n MOD 8 = n`]);;

let closure_bits8 = new_definition
 `closure_bits8 (v:byte) x y z <=> bit (closure_index3 x y z) v`;;
let closure_bits64 = new_definition
 `closure_bits64 (v:int64) a b c x y z <=> bit (closure_index6 a b c x y z) v`;;

let closure_port_bijection width letters bits idx def inj onto bound =
  let args = String.concat " " letters in
  let ty = String.concat "->" (List.map(fun _ -> "bool") (""::letters)) in
  let finite_ty = Printf.sprintf "%d word" width in
  let inj_goal = parse_term(Printf.sprintf
    "!u:%s. !v:%s. %s u = %s v <=> u = v" finite_ty finite_ty bits bits) in
  let dim = DIMINDEX_CONV(parse_term(Printf.sprintf "dimindex(:%d)" width)) in
  let inject = prove(inj_goal, REPEAT GEN_TAC THEN EQ_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM;def] THEN DISCH_TAC THEN
     REWRITE_TAC[WORD_EQ_BITS_ALT;dim] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     MP_TAC(SPEC `i:num` onto) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(REPEAT_TCL CHOOSE_THEN (SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[];
     DISCH_THEN SUBST1_TAC THEN REFL_TAC]) in
  let onto_goal = parse_term(Printf.sprintf "!f:%s. ?v:%s. %s v = f" ty finite_ty bits) in
  let witness = parse_term(Printf.sprintf
    "word_of_bits {n | ?%s. n = %s %s /\\ f %s}:%s" args idx args args finite_ty) in
  let surject = prove(onto_goal, GEN_TAC THEN EXISTS_TAC witness THEN
    REWRITE_TAC[FUN_EQ_THM;def;BIT_WORD_OF_BITS;dim;bound;IN_ELIM_THM;inj] THEN
    MAP_EVERY X_GEN_TAC (List.map (fun s -> mk_var(s,bool_ty)) letters) THEN EQ_TAC THENL
      [DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
       DISCH_TAC THEN MAP_EVERY EXISTS_TAC (List.map (fun s -> mk_var(s,bool_ty)) letters) THEN
       ASM_REWRITE_TAC[]]) in inject,surject;;
let CLOSURE_BITS8_INJ,CLOSURE_BITS8_ONTO =
  closure_port_bijection 8 ["x";"y";"z"] "closure_bits8" "closure_index3" closure_bits8
    CLOSURE_INDEX3_INJ CLOSURE_INDEX3_ONTO CLOSURE_INDEX3_BOUND;;
let CLOSURE_BITS64_INJ,CLOSURE_BITS64_ONTO =
  closure_port_bijection 64 ["a";"b";"c";"x";"y";"z"] "closure_bits64" "closure_index6" closure_bits64
    CLOSURE_INDEX6_INJ CLOSURE_INDEX6_ONTO CLOSURE_INDEX6_BOUND;;

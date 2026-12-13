(* The first three bits are the preceding operand/sum digit, the last three
   bits the current operand/sum digit. Supplying F for z expresses XOR. *)
let closure_digit = new_definition
 `closure_digit z a b c p q r <=>
    (r <=> ((p <=> q) <=>
        (((a /\ b) <=> (((a <=> b) <=> z) /\ (c <=> z))) <=> z)))`;;

let CLOSURE_DIGIT_ZERO = prove
 (`!p q r. closure_digit F F F F p q r <=> (r <=> ~(p <=> q))`,
  REWRITE_TAC[closure_digit] THEN CONV_TAC TAUT);;

let CLOSURE_DIGIT_SUC = prove
 (`!a b c p q r. closure_digit F a b c p q r <=>
    (r <=> ((p <=> q) <=> (a /\ b \/ (a \/ b) /\ ~c)))`,
  REWRITE_TAC[closure_digit] THEN CONV_TAC TAUT);;

let CLOSURE_ADD_DIGITS = prove
 (`!x y s:int64. s = word_add x y <=>
   closure_digit F F F F (bit 0 x) (bit 0 y) (bit 0 s) /\
   (!i. i+1 < 64 ==> closure_digit F (bit i x) (bit i y) (bit i s)
                              (bit(i+1) x) (bit(i+1) y) (bit(i+1) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CLOSURE_DIGIT_ZERO;CLOSURE_DIGIT_SUC] THEN
  EQ_TAC THENL
  [DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
    [REWRITE_TAC[CONJUNCT1 BIT_WORD_ADD_CLAUSES];
     REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 BIT_WORD_ADD_CLAUSES] THEN
     ASM_REWRITE_TAC[DIMINDEX_64]];
   STRIP_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT;DIMINDEX_64] THEN INDUCT_TAC THENL
    [ASM_REWRITE_TAC[CONJUNCT1 BIT_WORD_ADD_CLAUSES];
     REWRITE_TAC[ADD1] THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
     GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT2 BIT_WORD_ADD_CLAUSES] THEN
     ASM_SIMP_TAC[DIMINDEX_64;ARITH_RULE `i+1 < 64 ==> i < 64`]]]);;

let closure_frame = new_definition
 `closure_frame (p:A) q (f:B) g <=> p=q /\ f=g`;;

let CLOSURE_HINT_GRAPH = prove
 (`!f:7 word. !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3573751839 + 32 * val f):int32))) ==>
    (arm s t <=> (f = word 0 \/ f = word 34) /\
      closure_frame (read PC t) (word_add (read PC s) (word 4))
          (write PC (word 0) t) (write PC (word 0) s))`,
  GEN_TAC THEN MATCH_MP_TAC armstate_INDUCT THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CLOSURE_HINT_STEP;closure_frame] THEN
  ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN MESON_TAC[]);;

let closure_fetch_bytes w =
  let b k = (w lsr (8*k)) land 255 in
  let stmt = Printf.sprintf
    "!s p. aligned_bytes_loaded s p (bytelist_of_num 4 (val(word %d:int32))) <=>
     4 divides val p /\\ read memory s p = word %d /\\
     read memory s (word_add p (word 1)) = word %d /\\
     read memory s (word_add p (word 2)) = word %d /\\
     read memory s (word_add p (word 3)) = word %d" w (b 0) (b 1) (b 2) (b 3) in
  prove(parse_term stmt, REPEAT GEN_TAC THEN
    REWRITE_TAC[aligned_bytes_loaded;bytes_loaded;LENGTH_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `4=SUC(SUC(SUC(SUC 0)))`; bytelist_clauses; bytelist_of_num;CONS_11] THEN
    CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_add p (word 1)) (word 1):int64 = word_add p (word 2)`;
                WORD_RULE `word_add (word_add p (word 2)) (word 1):int64 = word_add p (word 3)`;
                WORD_RULE `word_add (word_add p (word 1)) (word 2):int64 = word_add p (word 3)`]);;
let CLOSURE_NOP_FETCH_BYTES = closure_fetch_bytes 0xd503201f;;
let CLOSURE_BTI_FETCH_BYTES = closure_fetch_bytes 0xd503245f;;

(* A single closed term wires the bounded chain, including its base digit. *)
let closure_ripple = new_definition
 `closure_ripple (x:A->bool) y s z first next has_next <=>
   closure_digit z z z z (x first) (y first) (s first) /\
   (!i. has_next i ==> closure_digit z (x i) (y i) (s i) (x(next i)) (y(next i)) (s(next i)))`;;
let closure_finish = new_definition
 `closure_finish (total:A->bool) p (f:B) g <=> ?q. total q /\ closure_frame p q f g`;;

let closure_word64_sum = new_definition
 `closure_word64_sum (x:int64) (y:int64) (s:int64) <=>
   closure_ripple (\i. bit i x) (\i. bit i y) (\i. bit i s) F 0 (\i. i+1) (\i. i+1 < 64)`;;

let CLOSURE_SUM_TOTAL = prove
 (`!x y s:int64. closure_word64_sum x y s <=> s = word_add x y`,
  REWRITE_TAC[closure_word64_sum;closure_ripple;GSYM CLOSURE_ADD_DIGITS]);;

let CLOSURE_HINT_CERTIFICATE = prove
 (`!f:7 word. !s t.
    aligned_bytes_loaded s (read PC s) (bytelist_of_num 4 (val(word(3573751839 + 32 * val f):int32))) ==>
    (arm s t <=> (f = word 0 \/ f = word 34) /\
      closure_finish (closure_word64_sum (read PC s) (word 4)) (read PC t)
         (write PC (word 0) t) (write PC (word 0) s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[CLOSURE_HINT_GRAPH] THEN
  REWRITE_TAC[closure_finish;CLOSURE_SUM_TOTAL;EXISTS_REFL] THEN MESON_TAC[]);;

let CLOSURE_BIT_COORDINATE = prove
 (`!w:N word. !i. bit i w <=> (val w DIV 2 EXP i) MOD 2 = 1`,
  REWRITE_TAC[BIT_VAL;ODD_MOD]);;
let CLOSURE_STATE_WORD_COORDINATES = List.map closure_word_coords [4;5;7;8;32;64;128];;

let closure_hint_total field fetch =
  let num = 0xd503201f + 32*field in
  let b k = (num lsr (8*k)) land 255 in
  let stmt = Printf.sprintf
    "!s t. read memory s (read PC s) = word %d /\\
     read memory s (word_add (read PC s) (word 1)) = word %d /\\
     read memory s (word_add (read PC s) (word 2)) = word %d /\\
     read memory s (word_add (read PC s) (word 3)) = word %d ==>
     (arm s t <=> 4 divides val (read PC s) /\\
      closure_finish (closure_word64_sum (read PC s) (word 4)) (read PC t)
          (write PC (word 0) t) (write PC (word 0) s))" (b 0) (b 1) (b 2) (b 3) in
  let norm = CONV_RULE(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) in
  let inst = norm (SPEC (parse_term(Printf.sprintf "word %d:7 word" field)) CLOSURE_HINT_CERTIFICATE)
  and image = norm fetch in
  prove(parse_term stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `4 divides val(read PC s)`
        THEN ASM_REWRITE_TAC[] THENL
         [MP_TAC(SPECL [`s:armstate`;`t:armstate`] inst) THEN ASM_REWRITE_TAC[image];
          ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED]]);;
let CLOSURE_NOP_TOTAL = closure_hint_total 0 CLOSURE_NOP_FETCH_BYTES;;
let CLOSURE_BTI_TOTAL = closure_hint_total 34 CLOSURE_BTI_FETCH_BYTES;;

let CLOSURE_NORMALIZED_FRAME = prove
 (`!s t. write PC (word 0) s = write PC (word 0) t <=>
    read registers s = read registers t /\ read simdregisters s = read simdregisters t /\
    read flags s = read flags t /\ read memory s = read memory t /\ read events s = read events t`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CLOSURE_ARM_EQUAL] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REWRITE_TAC[]);;

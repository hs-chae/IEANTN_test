(* One lane of the explicitly expanded AdvSIMD interleave/deinterleave circuit.
   Input and output offsets are in bits, independently of host byte order. *)
let closure_simd_lane = new_definition
 `closure_simd_lane (acc:int128) (x:int128) n src dst =
    word_or acc (word_shl (word_and (word_ushr x src) (word(2 EXP n - 1))) dst)`;;

let closure_shuffle_vars = [|"x";"y";"z"|];;
let closure_shuffle_circuit q k e ld p =
  let bits=if q then 128 else 64 in
  let lanes=bits/e in
  let text i = if q || not ld then closure_shuffle_vars.(i)
               else Printf.sprintf "(word_zx %s:int128)" closure_shuffle_vars.(i) in
  let step acc j =
    let idx=if ld then j*k+p else p*lanes+j in
    let source,slot=if ld then idx/lanes,idx mod lanes else idx mod k,idx/k in
    Printf.sprintf "(closure_simd_lane %s %s %d %d %d)" acc (text source) e (slot*e) (j*e) in
  let value=List.fold_left step "(word 0:int128)" (List.init lanes Fun.id) in
  if q || ld then value else "(word_zx "^value^":int64)";;

let closure_shuffle_native q k e ld p =
  let bits=if q then 128 else 64 in
  let input i = let x=closure_shuffle_vars.(i) in if q then x else
    if k=2 then "(word_subword "^x^" (0,64):int64)" else "(word_zx "^x^":int64)" in
  let joined=if k=2 then Printf.sprintf "(word_join y x:%d word)" (k*bits)
    else Printf.sprintf "(word_join z (word_join y x:%d word):%d word)" (2*bits) (3*bits) in
  if ld then
    let narrow=if k=2 then Printf.sprintf "(word_deinterleave%d_%s %s:%d word)" (bits/e) (if p=0 then "x" else "y") joined bits
      else Printf.sprintf "(word_subdeinterleave 3 %d %s %d:%d word)" e joined p bits in
    if q then narrow else "(word_zx "^narrow^":int128)"
  else
    let full=if k=2 then Printf.sprintf "(word_interleave%d %s %s:%d word)" (bits/e) (input 0) (input 1) (2*bits)
      else Printf.sprintf "(word_interleave %d [%s;%s;%s]:%d word)" e (input 0) (input 1) (input 2) (3*bits) in
    Printf.sprintf "(word_subword %s (%d,%d):%d word)" full (p*bits) bits bits;;

let closure_shuffle_goal q k e ld p =
  let bits=if q || not ld then 128 else 64 in
  parse_term(Printf.sprintf "%s %s = %s"
    (String.concat " " (List.init k (fun i -> Printf.sprintf "!%s:%d word." closure_shuffle_vars.(i) bits))) (closure_shuffle_native q k e ld p) (closure_shuffle_circuit q k e ld p));;

let closure_shuffle_defs =
  [closure_simd_lane;word_interleave;word_subdeinterleave;
   word_interleave2;word_interleave4;word_interleave8;word_interleave16;
   word_deinterleave2_x;word_deinterleave2_y;word_deinterleave4_x;word_deinterleave4_y;
   word_deinterleave8_x;word_deinterleave8_y;word_deinterleave16_x;word_deinterleave16_y;
   word_split_hi;word_split_lo;word_split_lohi;LET_DEF;LET_END_DEF;LENGTH];;
let closure_shuffle_rule q k e ld p =
  prove(closure_shuffle_goal q k e ld p,REPEAT GEN_TAC THEN REWRITE_TAC closure_shuffle_defs THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
    ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN CONV_TAC(ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    REWRITE_TAC[BIT_WORD_OF_BITS;IN_ELIM_THM;BIT_WORD_SUBWORD;BIT_WORD_ZX;BIT_WORD_JOIN;BIT_WORD_OR;
      BIT_WORD_SHL;BIT_WORD_USHR;BIT_WORD_AND;BIT_WORD_0] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
       DEPTH_CONV (NUM_RED_CONV ORELSEC EL_CONV)) THEN
    REWRITE_TAC[BIT_WORD_ZX;BIT_WORD_SUBWORD;BIT_WORD_JOIN] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

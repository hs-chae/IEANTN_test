(* The original rejected division class, re-expressed with the same physical
   bytes and successor relation used in the typed memory and multiply bridge. *)
let closure_udiv_vars = [`n:5 word`;`m:5 word`;`d:5 word`];;
let closure_udiv_word = `word (0x9ac00800 + val(m:5 word)*65536 + val(n:5 word)*32 + val(d:5 word)):int32`;;
let CLOSURE_UDIV_MASK32 = prove
 (list_mk_forall(closure_udiv_vars,
    mk_eq(list_mk_icomb "word_and" [closure_udiv_word;`word 0x7fe0fc00:int32`],`word 0x1ac00800:int32`)),
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_MUL; GSYM word_zx] THEN BITBLAST_TAC);;
let CLOSURE_XUDIV_PHYSICAL_NONE =
  let s = `s:armstate` and t = `t:armstate` in
  let source = SPECL [closure_udiv_word;s;t] CLOSURE_DIV_PHYSICAL_STUCK in
  let data = snd(dest_conj(fst(dest_imp(concl source)))) in
  let goal = list_mk_forall(closure_udiv_vars @ [s;t],
    mk_imp(data,mk_eq(list_mk_comb(`arm`,[s;t]),`0=1`))) in
  prove(goal, REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[source;SPECL closure_udiv_vars CLOSURE_UDIV_MASK32;ARITH_RULE `~(0=1)`]);;
let closure_udiv_physical_roots = ["xudiv",CLOSURE_XUDIV_PHYSICAL_NONE];;

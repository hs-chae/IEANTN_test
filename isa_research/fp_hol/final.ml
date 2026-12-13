let fp_red = DEPTH_CONV WORD_NUM_RED_CONV;;

let fp_fft_linked =
 let th = SPECL [`0x400088`;`lr:int64`] fp_fft_transfer in
 let p = lhand (concl th) in
 MP th (prove(p, REPEAT CONJ_TAC THEN
    FIRST [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
           MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN CONV_TAC fp_red THEN NO_TAC;
           CONV_TAC fp_red THEN NO_TAC]));;

let fp_ro_at = CONV_RULE fp_red (SPEC `0x420000` fp_fft_data64);;
let fp_split128 = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT);;
let fp_join = prove
 (`!(a:int64) (b:int64) (c:int64) (d:int64).
    (word_join a b:int128) = word_join c d <=> a = c /\ b = d`,
  REPEAT GEN_TAC THEN BITBLAST_TAC);;
let fp_halves = map (fun (h,l) ->
  CONV_RULE fp_red (INST [h,`c:int64`;l,`d:int64`] (SPEC_ALL fp_join))) fp_pairs;;

let fp_pre = el 1 (snd (strip_comb (concl fp_fft_linked)))
and fp_post = el 2 (snd (strip_comb (concl fp_fft_linked)));;

let FFTW_FOLDED_ORIGINAL_26 = prove(fp_public_goal,
 GEN_TAC THEN ENSURES_PRECONDITION_TAC fp_pre THEN CONJ_TAC THENL
 [REWRITE_TAC[fp_ro_at;fp_split128] THEN CONV_TAC fp_red THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC fp_red;
  ENSURES_POSTCONDITION_TAC fp_post THEN CONJ_TAC THENL
   [REWRITE_TAC[fp_split128] THEN CONV_TAC fp_red THEN
    REWRITE_TAC fp_halves THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC fp_fft_linked]]);;

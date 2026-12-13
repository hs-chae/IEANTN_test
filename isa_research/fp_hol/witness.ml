let fp_read_blob_after_write = prove
 (`!(a:int64) (bs:byte list) (s:armstate).
     LENGTH bs <= 2 EXP 64 ==>
     read (memory :> bytelist(a,LENGTH bs))
      (write (memory :> bytelist(a,LENGTH bs)) bs s) = bs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[bytelist;READ_COMPONENT_COMPOSE;WRITE_COMPONENT_COMPOSE;through;read;write] THEN
  ASM_SIMP_TAC[READ_WRITE_BYTES;DIMINDEX_64;EXP_MULT;ARITH_RULE `2 EXP 8 = 256`;
                  BYTELIST_OF_NUM_MOD;BYTELIST_OF_NUM_OF_BYTELIST]);;

let fp_blob_size def =
  CONV_RULE NUM_REDUCE_CONV (REWRITE_CONV[def;LENGTH] (mk_comb(`LENGTH:byte list->num`,lhand (concl def))));;
let fp_mc_size = fp_blob_size fp_fft_mc and fp_ro_size = fp_blob_size fp_fft_ro;;
let fp_load_blob a def n =
 let th = SPECL [a;lhand(concl def);`s:armstate`] fp_read_blob_after_write in
 let guard = prove(lhand(concl th),REWRITE_TAC[n] THEN CONV_TAC NUM_REDUCE_CONV) in
 GEN `s:armstate` (REWRITE_RULE[n] (MP th guard));;
let fp_load_mc = fp_load_blob `word 0x400088:int64` fp_fft_mc fp_mc_size
and fp_load_ro = fp_load_blob `word 0x420000:int64` fp_fft_ro fp_ro_size;;

let fp_image_orth = ORTHOGONAL_COMPONENTS_RULE
 (NONOVERLAPPING_DRIVERS [fp_range 0x400088 104 0x420000 128],[])
 `orthogonal_components (memory :> bytelist(word 0x400088,104))
                        (memory :> bytelist(word 0x420000,128))`;;
let fp_image_skip = MATCH_MP (prove
  (`orthogonal_components c d ==> !s y. read c (write d y s) = read c s`,
   SIMP_TAC[orthogonal_components])) fp_image_orth;;

let fp_caller = new_definition
 `fp_caller (lr:int64) (s:armstate) =
   write PC (word 0x400088) (write X0 (word 0x440000) (write X30 lr
     (write (memory :> bytelist(word 0x420000,128)) fp_fft_ro
        (write (memory :> bytelist(word 0x400088,104)) fp_fft_mc s))))`;;

let FFTW_FOLDED_ORIGINAL_ENTRY = prove
 (`!(lr:int64) (s:armstate).
    aligned_bytes_loaded (fp_caller lr s) (word 0x400088) fp_fft_mc /\
    read PC (fp_caller lr s) = word 0x400088 /\
    read X0 (fp_caller lr s) = word 0x440000 /\
    read X30 (fp_caller lr s) = lr /\
    bytes_loaded (fp_caller lr s) (word 0x420000) fp_fft_ro`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fp_caller;aligned_bytes_loaded;bytes_loaded;fp_mc_size;fp_ro_size] THEN
  CONV_TAC(TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  REWRITE_TAC[fp_image_skip;fp_load_mc;fp_load_ro] THEN
  CONV_TAC fp_red THEN CONV_TAC NUM_DIVIDES_CONV);;

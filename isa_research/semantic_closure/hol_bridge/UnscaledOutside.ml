(* Unsupported original SB part of the complete unscaled imm9 mask. *)
let CLOSURE_UNSCALED_OUTSIDE_NONE = isa_reject_cube 0xbfa00c00 0xb8800000;;
let CLOSURE_UNSCALED_OUTSIDE_TOTAL = prove
 (`!w:int32. !s t. word_and w (word 0xbfa00c00) = word 0xb8800000 /\
    read memory s (read PC s) = word((val w) MOD 256) /\
    read memory s (word_add (read PC s) (word 1)) = word((val w DIV 256) MOD 256) /\
    read memory s (word_add (read PC s) (word 2)) = word((val w DIV 65536) MOD 256) /\
    read memory s (word_add (read PC s) (word 3)) = word((val w DIV 16777216) MOD 256)
    ==> (arm s t <=> F)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `val(read PC s) MOD 4 = 0` THENL
    [ASM_MESON_TAC[CLOSURE_UNSCALED_OUTSIDE_NONE;CLOSURE_FETCH32_BYTES;ISA_FETCH_NONE];
     ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED;DIVIDES_MOD]]);;
let closure_unscaled_outside_roots=["outsideUnscaled",CLOSURE_UNSCALED_OUTSIDE_TOTAL];;

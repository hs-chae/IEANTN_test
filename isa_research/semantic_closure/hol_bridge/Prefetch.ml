(* The two adjacent address-mode forms of PRFM have no original SB decode.
   Preserve the physical fetched word and the actual original arm relation. *)
let closure_prefetch_outside value =
  let mask = 0xffe00c00 in
  let none = isa_reject_cube mask value in
  let goal = Printf.sprintf
    "!w:int32. !s t. word_and w (word %d) = word %d /\\
     read memory s (read PC s) = word((val w) MOD 256) /\\
     read memory s (word_add (read PC s) (word 1)) = word((val w DIV 256) MOD 256) /\\
     read memory s (word_add (read PC s) (word 2)) = word((val w DIV 65536) MOD 256) /\\
     read memory s (word_add (read PC s) (word 3)) = word((val w DIV 16777216) MOD 256)
     ==> (arm s t <=> F)" mask value in
  none, prove(parse_term goal,REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `val(read PC s) MOD 4 = 0` THENL
     [ASM_MESON_TAC[none;CLOSURE_FETCH32_BYTES;ISA_FETCH_NONE];
      ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED;DIVIDES_MOD]]);;
let CLOSURE_PRFUM_NONE,CLOSURE_PRFUM_TOTAL = closure_prefetch_outside 0xf8800000;;
let CLOSURE_PRFM_REG_NONE,CLOSURE_PRFM_REG_TOTAL = closure_prefetch_outside 0xf8a00800;;
let closure_prefetch_roots=["prfum",CLOSURE_PRFUM_TOTAL;"prfmReg",CLOSURE_PRFM_REG_TOTAL];;

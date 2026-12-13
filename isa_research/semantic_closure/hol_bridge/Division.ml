(* Source row dm.517 excludes the earlier CRC row and divides into SB variable
   shifts and Outside. Four raw cubes exhaust the latter. *)
let closure_dp_outside = new_definition
 `closure_dp_outside (w:int32) <=>
    word_and w (word 0x7fe00000) = word 0x1ac00000 /\
    ~(word_and w (word 0x7fe0e000) = word 0x1ac04000) /\
    ~(word_and w (word 0x7fe0f000) = word 0x1ac02000)`;;

let closure_dp_cubes =
  List.map (fun (m,v) -> isa_reject_cube m v)
    [0x7fe0e000,0x1ac00000; 0x7fe0f000,0x1ac03000;
     0x7fe0e000,0x1ac06000; 0x7fe08000,0x1ac08000];;

let CLOSURE_DP_OUTSIDE_NONE =
  let v = `w:int32` in
  let cond = mk_comb(`closure_dp_outside`,v) in
  let cases = list_mk_disj(List.map (fun th -> fst(dest_imp(concl(SPEC v th)))) closure_dp_cubes) in
  let guard = prove(mk_imp(cond,cases),REWRITE_TAC[closure_dp_outside] THEN BITBLAST_TAC) in
  prove(`!w:int32. closure_dp_outside w ==> decode w = NONE`,
    GEN_TAC THEN MESON_TAC(guard::closure_dp_cubes));;

let CLOSURE_DIV_PHYSICAL_STUCK = prove
 (`!w:int32. !s t. (word_and w (word 0x7fe0fc00) = word 0x1ac00800 \/
                       word_and w (word 0x7fe0fc00) = word 0x1ac00c00) /\
    read memory s (read PC s) = word((val w) MOD 256) /\
    read memory s (word_add (read PC s) (word 1)) = word((val w DIV 256) MOD 256) /\
    read memory s (word_add (read PC s) (word 2)) = word((val w DIV 65536) MOD 256) /\
    read memory s (word_add (read PC s) (word 3)) = word((val w DIV 16777216) MOD 256)
    ==> ~arm s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `val(read PC s) MOD 4 = 0` THENL
    [ASM_MESON_TAC[ISA_UDIV_NONE;ISA_SDIV_NONE;CLOSURE_FETCH32_BYTES;ISA_FETCH_NONE];
     ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED;DIVIDES_MOD]]);;

let CLOSURE_DP_OUTSIDE_TOTAL = prove
 (`!w:int32. !s t. closure_dp_outside w /\
    read memory s (read PC s) = word((val w) MOD 256) /\
    read memory s (word_add (read PC s) (word 1)) = word((val w DIV 256) MOD 256) /\
    read memory s (word_add (read PC s) (word 2)) = word((val w DIV 65536) MOD 256) /\
    read memory s (word_add (read PC s) (word 3)) = word((val w DIV 16777216) MOD 256)
    ==> ~arm s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `val(read PC s) MOD 4 = 0` THENL
    [ASM_MESON_TAC[CLOSURE_DP_OUTSIDE_NONE;CLOSURE_FETCH32_BYTES;ISA_FETCH_NONE];
     ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED;DIVIDES_MOD]]);;

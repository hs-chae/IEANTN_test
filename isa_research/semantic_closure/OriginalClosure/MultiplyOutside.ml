(* Complete complement of the four native s2n multiply cells, within the
   original DeepMind DP-three-source selector. Reject every competing original
   decode clause using a conflicting physical bit, then cover the remainder. *)
let closure_multiply_outside = new_definition
 `closure_multiply_outside (w:int32) <=>
    word_and w (word 0x7f000000) = word 0x1b000000 /\
    ~(word_and w (word 0x7fe00000) = word 0x1b000000) /\
    ~(word_and w (word 0xffe00000) = word 0x9ba00000) /\
    ~(word_and w (word 0xffe0fc00) = word 0x9bc07c00) /\
    ~(word_and w (word 0xffe0fc00) = word 0x9b407c00)`;;
let closure_mul_cubes = List.map (fun (mask,value) -> isa_reject_cube mask value)
 [0x7fe00000,0x1b200000;
  0xffc00000,0x1b400000;
  0xffe0c000,0x9b400000;
  0xffe0e000,0x9b404000;
  0xffe0f000,0x9b406000;
  0xffe0f800,0x9b407000;
  0xffe0fc00,0x9b407800;
  0xffe08000,0x9b408000;
  0xffe00000,0x9b600000;
  0xff800000,0x1b800000;
  0xffe00000,0x9b800000;
  0xffe0c000,0x9bc00000;
  0xffe0e000,0x9bc04000;
  0xffe0f000,0x9bc06000;
  0xffe0f800,0x9bc07000;
  0xffe0fc00,0x9bc07800;
  0xffe08000,0x9bc08000;
  0xffe00000,0x9be00000];;
let CLOSURE_MUL_OUTSIDE_NONE =
  let w = `w:int32` in
  let lhs = mk_comb(`closure_multiply_outside`,w) in
  let cases = list_mk_disj(List.map (fun th -> fst(dest_imp(concl(SPEC w th)))) closure_mul_cubes) in
  let cover = prove(mk_imp(lhs,cases),REWRITE_TAC[closure_multiply_outside] THEN BITBLAST_TAC) in
  let rec apply_cases cases rules =
    match rules with
    | [rule] -> MP (SPEC w rule) cases
    | rule::rest ->
      let a,b = dest_disj(concl cases) in
      DISJ_CASES cases (MP (SPEC w rule) (ASSUME a)) (apply_cases (ASSUME b) rest)
    | [] -> failwith "empty physical partition" in
  GEN w (DISCH lhs (apply_cases (MP cover (ASSUME lhs)) closure_mul_cubes));;
let CLOSURE_MUL_OUTSIDE_TOTAL = prove
 (`!w:int32. !s t. closure_multiply_outside w /\
    read memory s (read PC s) = word((val w) MOD 256) /\
    read memory s (word_add (read PC s) (word 1)) = word((val w DIV 256) MOD 256) /\
    read memory s (word_add (read PC s) (word 2)) = word((val w DIV 65536) MOD 256) /\
    read memory s (word_add (read PC s) (word 3)) = word((val w DIV 16777216) MOD 256)
    ==> ~arm s t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `val(read PC s) MOD 4 = 0` THENL
    [ASM_MESON_TAC[CLOSURE_MUL_OUTSIDE_NONE;CLOSURE_FETCH32_BYTES;ISA_FETCH_NONE];
     ASM_MESON_TAC[CLOSURE_FETCH_MISALIGNED;DIVIDES_MOD]]);;

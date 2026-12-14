let closure_register_negative mask value =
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
(* Unsupported encodings in raw register-offset mode. The five masks are
   disjoint and cover the omission of unsigned byte X-offset with S=1. *)
let closure_register_negatives =
  List.map (fun (name,more,value) ->
    let mask = 0x3f200c00 lor more and pattern = 0x38200800 lor value in
    let _,proof = closure_register_negative mask pattern in name,proof)
    ["badOption",0x4000,0;
     "xSigned",0xe000,0xe000;
     "wideWIndex",0x80006000,0x80004000;
     "wideSignedOp",0x8080e000,0x80806000;
     "byteXScale",0xc080f000,0x7000];;

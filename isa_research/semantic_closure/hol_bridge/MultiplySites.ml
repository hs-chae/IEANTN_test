(* The three physical PrimeCover words, including the overlapping MSUB destination. *)
let closure_site_multiply words th =
  let params = List.map (fun i -> parse_term(Printf.sprintf "word %d:5 word" i)) words in
  CONV_RULE (TOP_DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) (SPECL params th);;
let CLOSURE_PRIME_UMULH_STEP = closure_site_multiply [9;8;11] CLOSURE_UMULH_TOTAL;;
let CLOSURE_PRIME_MADD_STEP = closure_site_multiply [8;9;11;10] CLOSURE_XMADD_TOTAL;;
let CLOSURE_PRIME_MSUB_STEP = closure_site_multiply [13;12;13;11] CLOSURE_XMSUB_TOTAL;;

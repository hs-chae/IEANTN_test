(* Eliminate the overlap guard only for genuine writable GPRs. XZR is a
   constant component and its orthogonality behavior is different. *)
let ISA_ORTHO_READ = prove
 (`!(c:(A,B)component) (d:(A,C)component).
      orthogonal_components c d ==> !y s. read d (write c y s) = read d s`,
  SIMP_TAC[orthogonal_components]);;

let ISA_NOT_ORTHOGONAL_X_SELF = prove
 (`!c:(A,64 word)component. valid_component c ==> ~orthogonal_components c c`,
  GEN_TAC THEN REWRITE_TAC[valid_component] THEN STRIP_TAC THEN
  DISCH_THEN (MP_TAC o SPECL [`word 0:int64`; `write (c:(A,64 word)component) (word 1) (@s:A. T)`] o
    MATCH_MP ISA_ORTHO_READ) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;

let ISA_NOT_ORTHOGONAL_W_X = prove
 (`!c:(A,64 word)component. valid_component c ==> ~orthogonal_components (c :> zerotop_32) c`,
  GEN_TAC THEN REWRITE_TAC[valid_component] THEN STRIP_TAC THEN
  DISCH_THEN (MP_TAC o SPECL [`word 0:int32`; `write (c:(A,64 word)component) (word 1) (@s:A. T)`] o
    MATCH_MP ISA_ORTHO_READ) THEN ASM_REWRITE_TAC[WRITE_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV);;

let isa_overlap_rules = List.concat_map (fun reg ->
  let c = parse_term reg in
  let valid = VALID_COMPONENT_CONV (list_mk_icomb "valid_component" [c]) in
  [MATCH_MP ISA_NOT_ORTHOGONAL_X_SELF valid; MATCH_MP ISA_NOT_ORTHOGONAL_W_X valid])
  ("SP" :: List.init 31 (fun i -> "X" ^ string_of_int i));;

let isa_repair_overlaps input output =
  let ic = open_in input and oc = open_out output in
  output_string oc ((input_line ic) ^ "\n");
  (try while true do
    let row = input_line ic in match String.split_on_char '\t' row with
    | word::seed::"unresolved"::_ ->
      let w = int_of_string ("0x" ^ word) in
      (try let th = CONV_RULE (RAND_CONV (REWRITE_CONV isa_overlap_rules)) (isa_generic_step w) in
           let fresh = isa_broad_row w th (int_of_string seed) in
           output_string oc (String.concat "\t" (word::seed::fresh) ^ "\n")
       with _ -> output_string oc (row ^ "\n"))
    | _ -> output_string oc (row ^ "\n")
  done with End_of_file ->()); close_in ic; close_out oc;;

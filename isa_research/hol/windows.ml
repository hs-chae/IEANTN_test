(* Close byte-window projections on overlapping and unequal-width native stores. *)
let isa_window_rule width =
  let tm = parse_term(Printf.sprintf
    "!s a b v. read memory (write (memory :> bytes%d a) v s) b = (if val(word_sub b a) < %d then word(limb 8 (val v) (val(word_sub b a))) else read memory s b)"
    width (width / 8)) in
  prove(tm, REPEAT GEN_TAC THEN REWRITE_TAC[bytes8;bytes16;bytes32;bytes64;bytes128;bytes256;bytes512; WRITE_COMPONENT_COMPOSE] THEN
    CONV_TAC (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
    REWRITE_TAC[WRITE_BYTES;asword;through;write]);;
let isa_window_rules = List.map isa_window_rule [8;16;32;64;128;256;512];;

let isa_complete_window raw seed =
  let n = int_of_string ("0x" ^ raw) in
  let probe = if seed = 0 then "13" else "18446744073709551603" in
  let inputs = isa_full_inputs n seed in
  let raw_step = isa_generic_step n in
  let instantiated = CONV_RULE (RAND_CONV (isa_broad_conv inputs)) raw_step in
  let target = match rhs (concl instantiated) with
    | Comb(Comb(Const("=",_),p),t) when aconv t isa_end -> p
    | Comb(Comb(Const("=",_),t),p) when aconv t isa_end -> p
    | _ -> failwith "expected a singleton native outcome" in
  let term = list_mk_icomb "read" [parse_term ("memory :> bytes64 (word " ^ probe ^ ")"); target] in
  (PURE_REWRITE_CONV [READ_MEMORY_BYTESIZED_SPLIT; ISA_BYTE_READ] THENC
   TOP_DEPTH_CONV (GEN_REWRITE_CONV I isa_window_rules ORELSEC COMPONENT_READ_OVER_WRITE_CONV) THENC
   REWRITE_CONV inputs THENC DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV) THENC
   REWRITE_CONV [COND_CLAUSES] THENC REWRITE_CONV[limb] THENC
   DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV) THENC
   REWRITE_CONV[] THENC DEPTH_CONV WORD_NUM_RED_CONV) term;;

let isa_window_serial src dst =
  let ic = open_in src and oc = open_out dst in
  ignore(input_line ic);
  output_string oc "word\tseed\tprobe_bytes64_decimal\n";
  (try while true do
    let row = String.split_on_char '\t' (input_line ic) in
    match row with
    | word::seed::"singleton"::_ when List.nth row 9 = "?" ->
        let th = isa_complete_window word (int_of_string seed) in
        (match rhs (concl th) with
         | Comb(Const("word",_),v) when is_numeral v ->
            Printf.fprintf oc "%s\t%s\t%s\n" word seed (Num.string_of_num(dest_numeral v))
         | _ -> failwith ("residual native window at " ^ word ^ "/" ^ seed))
    | _ -> ()
  done with End_of_file -> ()); close_in ic; close_out oc;;

let isa_complete_windows broad out =
  isa_parallel_table (function
    | word::seed::"singleton"::_ as row when List.nth row 9 = "?" -> Some(word,seed)
    | _ -> None)
    (function word::seed::_ -> word,seed | _ -> failwith "bad window row")
    (fun key -> [key]) isa_window_serial broad out;;

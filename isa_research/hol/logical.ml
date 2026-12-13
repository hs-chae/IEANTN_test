(* Prove equality of the native decode relation for the two concrete words. *)
let ISA_ROTATE_PAIR_ACTION =
  let first = isa_decode 0x1202f000 in
  let expected = `SOME (arm_AND W0 W0 (rvalue (word 0x55555555)))` in
  if not (aconv (rhs (concl first)) expected) then failwith "unexpected immediate";
  first;;

let ISA_ROTATE_PAIR_EQUAL =
  TRANS ISA_ROTATE_PAIR_ACTION (SYM (isa_decode 0x1200f000));;

let ISA_ROTATE_MOD_ADD = prove
 (`!u v k. u MOD k = v MOD k ==> !i. (i + u) MOD k = (i + v) MOD k`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN ASM_REWRITE_TAC[]);;

let ISA_ROTATE_MOD = prove
 (`!N (r:6 word) r' (is:6 word).
    let k = 2 EXP (6 - word_clz (word_join (word1 N) (word_not is):7 word)) in
    val r MOD k = val r' MOD k ==>
    (decode_bitmask N r is : (A word)option) = decode_bitmask N r' is`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN (ASSUME_TAC o MATCH_MP ISA_ROTATE_MOD_ADD) THEN
  ASM_REWRITE_TAC[decode_bitmask;LET_DEF;LET_END_DEF]);;

let isa_logical_serial source dst =
  let ic = open_in source and oc = open_out dst in
  ignore (input_line ic);
  output_string oc "word\tstatus\tmask_hex\taction_or_error\n";
  (try while true do
    let row = input_line ic in match isa_hex_word row with
    | None -> ()
    | Some w ->
      let status,mask,action =
        try match rhs (concl (isa_decode w)) with
        | Const("NONE",_) -> "rejected","","NONE"
        | Comb(Const("SOME",_),act) ->
          let hd,args = strip_comb act in
          if name_of hd <> "arm_AND" then failwith "expected native AND";
          (match List.nth args 2 with
           | Comb(Const("rvalue",_),Comb(Const("word",_),v)) when is_numeral v ->
             "accepted",Printf.sprintf "%Lx" (Int64.of_string ("0u" ^ Num.string_of_num (dest_numeral v))),isa_action act
           | _ -> failwith ("nonliteral AND operand: " ^ isa_action act))
        | _ -> failwith "noncanonical decode"
        with exn -> "unresolved","",isa_compact (Printexc.to_string exn) in
      Printf.fprintf oc "%08x\t%s\t%s\t%s\n" w status mask action
  done with End_of_file -> ()); close_in ic; close_out oc;;

(* Lift the two rotation encodings to every Rd/Rn and all four W-form
   opcodes. No decoder restriction or operand alias is stipulated. *)
let isa_rotation_pos = lazy(snd (bm_build_pos_tree (rhs (concl isa_decode_th))));;

let isa_rotation_field_th opc rotation =
  let base = 0x1200f000 lor (opc lsl 29) lor (rotation lsl 16) in
  let raw = parse_term (Printf.sprintf
    "word (%d + val (n:5 word) * 2 EXP 5 + val (d:5 word)):int32" base) in
  let leaf = hd (snd (snd (get_dt
    (Array.init 32 (fun k -> Some (base land (1 lsl k) <> 0))) (Lazy.force isa_rotation_pos)))) in
  let cv = INST [`F`,`sf:bool`; `F`,`N:bool`;
    mk_comb(`word:num->2 word`,mk_small_numeral opc),`opc:2 word`;
    mk_comb(`word:num->6 word`,mk_small_numeral rotation),`immr:6 word`;
    `word 60:6 word`,`imms:6 word`; `n:5 word`,`Rn:5 word`; `d:5 word`,`Rd:5 word`] in
  let th = CONV_RULE (RAND_CONV ISA_RAW_CBV)
    (TRANS (SPEC raw decode) (cv (INST [raw,isa_var] leaf))) in
  let expected = parse_term (Printf.sprintf
    "SOME (arm_%s (%s d) (WREG' n) (rvalue (word 0x55555555)))"
    [|"AND";"ORR";"EOR";"ANDS"|].(opc) (if opc=3 then "WREG'" else "WREG_SP")) in
  if not(aconv (rhs(concl th)) expected) then failwith("unexpected " ^ isa_text th);
  prove(concl th, MATCH_MP_TAC (DISCH_ALL th) THEN
    MAP_EVERY SPEC_TAC [`d:5 word`,`d:5 word`;`n:5 word`,`n:5 word`] THEN
    REWRITE_TAC[FORALL_VAL_GEN; VAL_WORD; CONSPAT_pat_set; NILPAT_pat_set; word1; bitval] THEN
    CONV_TAC (DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC);;

let isa_rotation_fields out =
  let oc = open_out out in
  List.iter (fun opc ->
    let canonical = isa_rotation_field_th opc 0 and alias = isa_rotation_field_th opc 2 in
    isa_closed_row oc ("ISA_ROTATION_CANONICAL_" ^ string_of_int opc,canonical);
    isa_closed_row oc ("ISA_ROTATION_ALIAS_" ^ string_of_int opc,alias);
    isa_closed_row oc ("ISA_ROTATION_EQUAL_" ^ string_of_int opc,TRANS alias (SYM canonical))) (0--3);
  close_out oc;;

let isa_logical source dst facts =
  let oc = open_out facts in
  List.iter (isa_closed_row oc) ["ISA_ROTATE_PAIR_ACTION",ISA_ROTATE_PAIR_ACTION;
    "ISA_ROTATE_PAIR_EQUAL",ISA_ROTATE_PAIR_EQUAL;"ISA_ROTATE_MOD",ISA_ROTATE_MOD];
  close_out oc;
  isa_rotation_fields (Filename.concat (Filename.dirname facts) "rotated_fields.tsv");
  isa_parallel_table (function word::_ -> Some word | _ -> None)
    (function word::_ -> word | _ -> failwith "bad mask row") (fun w -> [w])
    isa_logical_serial source dst;;

(* For a supported word, expand the original action, preserving all writes,
   including events and memory. Then instantiate the common numerical inputs
   using theorem-producing rewrite conversions. *)
let isa_st = `s:armstate` and isa_end = `t:armstate`;;
let isa_u64max = Num.num_of_string "18446744073709551615";;

let isa_seed seed pc =
  let value i = if seed = 0 then num (i+1) else isa_u64max -/ num i in
  let eq_text lhs value = ASSUME (parse_term (lhs ^ " = word " ^ Num.string_of_num value)) in
  let regs = List.init 31 (fun i -> eq_text ("read X" ^ string_of_int i ^ " s") (value i)) in
  let flags = List.map (fun f -> let tm = parse_term ("read " ^ f ^ " s") in
    ASSUME (if seed = 0 then mk_neg tm else tm)) ["NF";"ZF";"CF";"VF"] in
  eq_text "read PC s" (num pc) :: eq_text "read SP s" (num 0x430000) :: (regs @ flags);;

let isa_reduce seed =
  REWRITE_CONV [XREG_NE_SP; SEQ; condition_semantics] THENC
  GEN_REWRITE_CONV ONCE_DEPTH_CONV [assign] THENC
  TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [WRITE_RVALUE] THENC
  REWRITE_CONV seed THENC
  DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC apply_extra_word_convs) THENC
  REWRITE_CONV [] THENC TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV;;

let isa_generic_step n =
  let dth = isa_decode n in
  let some = is_comb (rhs (concl dth)) in
  let fetched = MATCH_MP (if some then ISA_FETCH_SOME else ISA_FETCH_NONE) dth in
  let at = UNDISCH (SPECL [isa_st;isa_end] fetched) in
  if not some then at else
  CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV ARM_EXEC_CONV THENC isa_reduce [])) at;;

let isa_symbolic n = GEN_ALL (DISCH_ALL (isa_generic_step n));;

let isa_summarize seed n pc =
  let raw = isa_generic_step n in
  if is_neg (concl raw) then "none","no successor","","","" else
  let inputs = isa_seed seed pc in
  let th = CONV_RULE (RAND_CONV (isa_reduce inputs)) raw in
  let post = rhs (concl th) in
  let target = match post with
    | Comb(Comb(Const("=",_),p),t) when aconv t isa_end -> p
    | Comb(Comb(Const("=",_),t),p) when aconv t isa_end -> p
    | _ -> failwith ("unexpected post " ^ isa_action post) in
  let project component =
    let term = list_mk_icomb "read" [parse_term component;target] in
    let proj = (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
      REWRITE_CONV inputs THENC DEPTH_CONV WORD_NUM_RED_CONV THENC REWRITE_CONV[]) term in
    rhs (concl proj) in
  let number c = match project c with
    | Comb(Const("word",_),n) -> Num.string_of_num(dest_numeral n)
    | t -> failwith ("non-numeral projection " ^ c ^ ": " ^ isa_action t) in
  let flags = List.fold_left (fun v c -> let b = project c in
      if b = `T` then v*2+1 else if b = `F` then v*2
      else failwith ("non-Boolean " ^ isa_action b)) 0 ["NF";"ZF";"CF";"VF"] in
  "singleton",isa_action target,number "PC",string_of_int flags,
  String.concat "," (List.init 31 (fun i -> number ("X" ^ string_of_int i)));;

let isa_workload sites observations universal =
  let ic = open_in sites and oc = open_out observations and uc = open_out universal in
  output_string oc "word\tsite\tpc_in\tseed\toutcome\tfull_update_or_error\tpc_out_decimal\tnzcv\tx0_to_x30_decimal\n";
  output_string uc "word\tsite\tsymbolic_fetched_relation\n";
  ignore(input_line ic);
  (try while true do
    let line = input_line ic in
    match String.split_on_char '\t' line with
    | [word;site;pc] ->
      let n = int_of_string ("0x" ^ word) and addr = int_of_string ("0x" ^ pc) in
      (try let th = isa_symbolic n in
        if hyp th <> [] then failwith "open theorem";
        Printf.fprintf uc "%s\t%s\t%s\n" word site (isa_text th)
      with exn -> Printf.fprintf uc "%s\t%s\tUNRESOLVED %s\n" word site (Printexc.to_string exn));
      List.iter (fun seed ->
        let status,update,pcout,flags,regs =
          try isa_summarize seed n addr with exn -> "unresolved",isa_compact (Printexc.to_string exn),"","","" in
        Printf.fprintf oc "%s\t%s\t%s\t%d\t%s\t%s\t%s\t%s\t%s\n"
          word site pc seed status update pcout flags regs) [0;1];
      flush oc; flush uc
    | _ -> failwith "invalid site table"
  done with End_of_file -> ());
  close_in ic; close_out oc; close_out uc;;

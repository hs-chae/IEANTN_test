(* An original HOL theorem for the acceptance predicate on each decoder arm.
   The pattern premise binds all raw fields, while the reduced RHS retains
   only variables that influence acceptance. *)
let ISA_SOME_COND = prove
 (`!p (a:A option) b. is_some (if p then a else b) <=> if p then is_some a else is_some b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let ISA_SOME_BIND = prove
 (`!x:A option. !f:A->B option. is_some (x >>= f) <=> ?a. x = SOME a /\ is_some (f a)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[obind;is_some;OPTION_DISTINCT;OPTION_INJ] THEN MESON_TAC[]);;

let ISA_EXISTS_SOME = prove
 (`(!x:A option. (?a. x = SOME a) <=> is_some x)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[is_some;OPTION_DISTINCT;OPTION_INJ] THEN MESON_TAC[]);;

let ISA_TWO_BIT = prove
 (`!x:2 word. x = word 0 \/ x = word 1 \/ x = word 2 \/ x = word 3`, BITBLAST_TAC);;

let isa_options_2 field rules =
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC field ISA_TWO_BIT) THEN
  REWRITE_TAC rules THEN CONV_TAC (TOP_DEPTH_CONV BITMATCH_SEQ_CONV) THEN
  REWRITE_TAC[is_some] THEN CONV_TAC WORD_REDUCE_CONV;;

let ISA_LOGOP_SOME = prove
 (`!opc N (rd:(armstate,A word)component) rn rm. is_some (arm_logop opc N rd rn rm)`,
  isa_options_2 `opc:2 word` [arm_logop]);;

let ISA_MOVOP_SOME = prove
 (`!opc (rd:(armstate,A word)component) imm pos.
    is_some (arm_movop opc rd imm pos) <=> ~(opc = word 1)`,
  isa_options_2 `opc:2 word` [arm_movop]);;

let ISA_LSVOP_SOME = prove
 (`!op2 (rd:(armstate,A word)component) rn rm. is_some (arm_lsvop op2 rd rn rm)`,
  isa_options_2 `op2:2 word` [arm_lsvop]);;

let ISA_SOME_OPTION_MAP = prove
 (`!x:A option. !f:A->B. is_some (match x with SOME i -> SOME (f i) | NONE -> NONE)
    <=> is_some x`,
  MATCH_MP_TAC option_INDUCT THEN REPEAT STRIP_TAC THEN
  CONV_TAC (TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[is_some]);;

let isa_size t = match type_of t with
  | Tyapp("bool",[]) -> 1
  | Tyapp("word",[n]) -> dest_small_numeral (mk_numeral (dest_finty n))
  | _ -> failwith ("non-field parameter " ^ isa_action t);;

let isa_case_field f w =
  if type_of f = bool_ty then (if w = 0 then `F` else `T`) else
  mk_comb(mk_const("word",[dest_word_ty(type_of f),`:N`]),mk_small_numeral w);;

let isa_domain_formula k sub =
  let core = TRANS isa_decode_th sub in
  let th = AP_TERM `is_some:(armstate->armstate->bool)option->bool` core in
  let conv = REWRITE_CONV [ISA_SOME_COND; is_some; ISA_SOME_BIND; ISA_EXISTS_SOME;
    arm_ccop; arm_bfmop; ISA_MOVOP_SOME; ISA_LOGOP_SOME; ISA_LSVOP_SOME;
    ISA_SOME_OPTION_MAP; decode_bitmask; arm_adv_simd_expand_imm;
    arm_adcop; arm_addop; arm_csop; LET_DEF; LET_END_DEF] in
  CONV_RULE (RAND_CONV (conv THENC TOP_DEPTH_CONV BETA_CONV THENC conv)) th;;

let isa_domains out =
  let oc = open_out out in output_string oc "branch\tdepends\twidth\tformula\n";
  let expr = rhs (concl isa_decode_th) in
  let pats = bm_analyze_clauses 32 (rand expr) in
  let tree = Lazy.force isa_add_pos in
  List.iteri (fun i p ->
    let th = isa_domain_formula (i+1) (hd (snd (snd (get_dt p tree)))) in
    let rhs = rhs (concl th) in let vars = frees rhs in
    Printf.fprintf oc "%d\t%s\t%d\t%s\n" (i+1)
      (String.concat "," (List.map (fun v->fst(dest_var v)) vars))
      (List.fold_left (fun n x -> n+isa_size x) 0 vars) (isa_action rhs)) pats;
  close_out oc;;

let isa_domain_count outfile factsfile =
  let oc = open_out outfile and fc = open_out factsfile in
  let bc = open_out (Filename.concat (Filename.dirname outfile) "control_table.tsv") in
  output_string bc "arm\tcontrol_fields_msb_first\taccept_lsb_first_hex\tunresolved_lsb_first_hex\n";
  let hex bytes = String.concat "" (List.init (Bytes.length bytes)
    (fun i -> Printf.sprintf "%02x" (Char.code (Bytes.get bytes i)))) in
  output_string oc "arm\tmask\tvalue\traw_words\tcontrol_fields\tcontrol_bits\taccepted_controls\trejected_controls\tunresolved_controls\taccepted_words\trejected_words\tunresolved_words\n";
  let expression = rhs (concl isa_decode_th) in
  let pats = bm_analyze_clauses 32 (rand expression) in
  (* Independently check the native bitmatch's disjointness; verify disjoint
     cubes, size sums, and official census masks again in domain_check.py. *)
  bm_check_disjointness expression;
  let conv = REWRITE_CONV[word1; bitval; DIMINDEX_64; DIMINDEX_32] THENC
    ISA_RAW_CBV THENC WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC REWRITE_CONV[] in
  List.iteri (fun k pat ->
    let mask = ref 0 and value = ref 0 and width = ref 0 in
    Array.iteri (fun i b -> match b with
     | None -> incr width
     | Some yes -> mask := !mask lor (1 lsl i);
                   if yes then value := !value lor (1 lsl i)) pat;
    let th = isa_domain_formula k (hd (snd (snd (get_dt pat (Lazy.force isa_add_pos))))) in
    let logical = GEN_ALL (DISCH_ALL th) in
    if hyp logical <> [] then failwith "open domain theorem";
    Printf.fprintf fc "ISA_SUPPORT_%03d\t%s\n" (k+1) (isa_text logical);
    let p = rhs (concl th) in
    let fvars = sort (fun a b -> compare (fst(dest_var a)) (fst(dest_var b)) <= 0) (frees p) in
    let nbits = List.fold_left (fun n x-> n+isa_size x) 0 fvars in
    if nbits > !width then failwith "control width exceeds raw cube";
    let accepted = ref 0 and rejected = ref 0 and unresolved = ref 0 and idx = ref 0 in
    let allowed = Bytes.make (((1 lsl nbits)+7)/8) '\000'
    and pending = Bytes.make (((1 lsl nbits)+7)/8) '\000' in
    let mark bytes = let at = !idx/8 in
      Bytes.set bytes at (Char.chr (Char.code (Bytes.get bytes at) lor (1 lsl (!idx mod 8)))) in
    let rec enumerate assignments = function
    | [] ->
       let term = vsubst assignments p in
       if frees term <> [] then failwith "support test has free variables";
       let decision = conv term in
       if hyp decision <> [] || not(aconv (lhs(concl decision)) term) then failwith "bad cell";
       let result = rhs(concl decision) in
       (if result = `T` then (incr accepted; mark allowed)
        else if result = `F` then incr rejected else (incr unresolved; mark pending));
       incr idx
    | f::more -> for x = 0 to (1 lsl isa_size f)-1 do enumerate ((isa_case_field f x,f)::assignments) more done in
    enumerate [] fvars;
    if !idx <> 1 lsl nbits then failwith "incomplete valuation table";
    Printf.fprintf bc "%d\t%s\t%s\t%s\n" (k+1)
      (String.concat "," (List.map (fun x->fst(dest_var x)) fvars)) (hex allowed) (hex pending);
    let factor = 1 lsl (!width-nbits) in
    Printf.fprintf oc "%d\t%08x\t%08x\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n%!"
      (k+1) !mask !value (1 lsl !width) (String.concat "," (List.map (fun x->fst(dest_var x)) fvars))
      nbits !accepted !rejected !unresolved (!accepted*factor) (!rejected*factor) (!unresolved*factor)) pats;
  close_out oc; close_out fc; close_out bc;;

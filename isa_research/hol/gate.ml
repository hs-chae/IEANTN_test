(* HOL Light / s2n-bignum evidence exporter. The theorem checked for every
   row, including rejection, has decode (word n) on the left and no premises. *)

let _ = List.iter (fun color -> color := None)
  [printer_color_const; printer_color_resword; printer_color_binder;
   printer_color_infix; printer_color_prefix; printer_color_type;
   printer_color_typevar; printer_color_itypevar];;

let isa_word n = mk_comb (`word:num->int32`, mk_numeral (num n));;

let isa_hex_word row =
  match String.split_on_char '\t' row with
  | raw::_ when String.length raw = 8 -> Some (int_of_string ("0x" ^ raw))
  | "word"::_ -> None
  | [] -> None
  | _ -> failwith ("invalid 32-bit raw word: " ^ row);;

let isa_compact text =
  String.concat " " (List.filter (fun s -> s <> "")
    (String.split_on_char ' ' (String.map (function '\n'|'\t'|'\r' -> ' ' | c -> c) text)));;

let isa_text th = isa_compact (string_of_term (concl th));;
let isa_action tm = isa_compact (string_of_term tm);;

(* The upstream fast decoder looks for a successful positive pattern and
   raises on an uncovered word. Reuse its decision-tree *proofs* to eliminate
   most branches, then use the total sequential bitmatch conversion at leaves. *)
let isa_var = `iw:int32`;;
let isa_decode_th = SPEC isa_var decode;;
let isa_tree = lazy (
  map_dt (fun th -> th, lazy (bm_seq_numeral (rhs (concl th))))
    (snd (bm_build_tree (rhs (concl isa_decode_th)))));;

let isa_bit_proof p = if is_neg p then EQF_ELIM (WORD_RED_CONV (dest_neg p))
                       else EQT_ELIM (WORD_RED_CONV p);;

let isa_slow_word n =
  let w = isa_word n in
  let flags = Array.init 32 (fun k -> Some ((n land (1 lsl k)) <> 0)) in
  let _,(leaf,pass) = get_dt flags (Lazy.force isa_tree) in
  let restricted = INST [w,isa_var] leaf in
  let th = itlist (fun p -> PROVE_HYP (isa_bit_proof p)) (hyp restricted) restricted in
  let explicit = TRANS (TRANS (SPEC w decode) th) (snd ((Lazy.force pass) (num n))) in
  let tail = ISA_RAW_CBV (rhs (concl explicit)) in
  let result = TRANS explicit tail in
  (* The move-wide helper has a reserved opcode not covered by a positive
     bitmatch case. Resolve it with the original logical definition. *)
  match rhs (concl result) with
  | Const("NONE",_) | Comb(Const("SOME",_),_) -> result
  | _ -> CONV_RULE (RAND_CONV (REWRITE_CONV [arm_movop] THENC
              TOP_DEPTH_CONV BITMATCH_SEQ_CONV THENC ISA_RAW_CBV)) explicit;;

let isa_decode n =
  let tm = mk_comb (`decode`,isa_word n) in
  let th = try PURE_DECODE_CONV tm with Failure _ -> isa_slow_word n in
  if hyp th <> [] || not (aconv (lhs (concl th)) tm) then failwith "open or wrong theorem";
  match rhs (concl th) with
  | Const("NONE",_) -> th
  | Comb(Const("SOME",_),_) -> th
  | _ -> failwith ("incomplete conversion " ^ isa_text th);;

let isa_probe input output =
  let ic = open_in input and oc = open_out output in
  let rows = ref 0 and rejected = ref 0 and unresolved = ref 0 in
  output_string oc "word\tstatus\taction_or_error\n";
  (try while true do
    match isa_hex_word (input_line ic) with
    | None -> ()
    | Some n ->
        incr rows;
        let status,action =
          try
            match rhs (concl (isa_decode n)) with
            | Const("NONE",_) -> incr rejected; "rejected","NONE"
            | Comb(Const("SOME",_),inst) -> "accepted",isa_action inst
            | _ -> failwith "non-canonical option"
          with exn -> incr unresolved; "unresolved",isa_compact (Printexc.to_string exn) in
        Printf.fprintf oc "%08x\t%s\t%s\n" n status action;
        if !rows mod 100 = 0 then flush oc
  done with End_of_file -> ());
  close_in ic; close_out oc;
  Printf.printf "ISA_PROBE_DONE %d rejected=%d unresolved=%d\n%!" !rows !rejected !unresolved;;

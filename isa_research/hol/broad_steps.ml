let ISA_ANY_STATE = prove
 (`!(s:armstate) t. ASSIGNS entirety s t`,
  REWRITE_TAC[ASSIGNS; assign; WRITE_ENTIRETY] THEN MESON_TAC[]);;

let ISA_BYTE_READ = prove
 (`!s a. read (memory :> bytes8 a) s = read memory s a`,
  REWRITE_TAC[BYTES8_ELEMENT; READ_COMPONENT_COMPOSE; READ_ELEMENT]);;

let isa_full_inputs n seed =
  let byte at = (n lsr (8*at)) land 255 in
  let mem = List.fold_right (fun i rest -> Printf.sprintf
    "if a = word %d then word %d else %s" (0x400000+i) (byte i) rest) (0--3) "word 165" in
  ASSUME(parse_term ("read memory s = (\\a:int64. " ^ mem ^ ")")) ::
  (isa_seed seed 0x400000 @ List.init 32 (fun i -> ASSUME(parse_term
      (Printf.sprintf "read Q%d s = word 0" i))));;

let isa_broad_conv inputs =
  isa_reduce inputs THENC REWRITE_CONV [ISA_ANY_STATE; aligned] THENC
  DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC DIVIDES_CONV) THENC REWRITE_CONV[] THENC
  PURE_REWRITE_CONV [READ_MEMORY_BYTESIZED_SPLIT; ISA_BYTE_READ] THENC
  REWRITE_CONV inputs THENC DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC apply_extra_word_convs) THENC
  REWRITE_CONV[] THENC DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC apply_extra_word_convs) THENC
  REWRITE_CONV[SEQ; SEQ_ID; seq; assign] THENC
  TOP_DEPTH_CONV UNWIND_CONV THENC REWRITE_CONV[];;

let isa_broad_row n raw seed =
  let inputs = isa_full_inputs n seed in
  let out = rhs (concl (CONV_RULE (RAND_CONV (isa_broad_conv inputs)) raw)) in
  if out = `T` then ["all_states";"true";"";"";"";"";"";""] else
  let target = match out with
    | Comb(Comb(Const("=",_),p),t) when aconv t isa_end -> p
    | Comb(Comb(Const("=",_),t),p) when aconv t isa_end -> p
    | _ -> failwith ("residual relation: " ^ isa_action out) in
  let eval = (TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
      PURE_REWRITE_CONV [READ_MEMORY_BYTESIZED_SPLIT; ISA_BYTE_READ] THENC
      REWRITE_CONV inputs THENC DEPTH_CONV WORD_NUM_RED_CONV THENC REWRITE_CONV[] THENC
      DEPTH_CONV WORD_NUM_RED_CONV) in
  let readout c =
    let tm = list_mk_icomb "read" [parse_term c;target] in
    let th = eval tm in
    match rhs (concl th) with
    | Comb(Const("word",_),v) when is_numeral v -> Num.string_of_num (dest_numeral v)
    | v when v = `T` -> "1"
    | v when v = `F` -> "0"
    | _ -> "?" in
  let cells prefix count = String.concat "," (List.init count (fun i -> readout (prefix ^ string_of_int i))) in
  let probe = if seed = 0 then "13" else "18446744073709551603" in
  ["singleton";isa_action target;readout "PC";readout "SP";
   String.concat "" (List.map readout ["NF";"ZF";"CF";"VF"]);
   cells "X" 31; cells "Q" 32;readout ("memory :> bytes64 (word " ^ probe ^ ")")];;

let isa_broad_steps decodes outfile seeds =
  let ic = open_in decodes and oc = open_out outfile in
  output_string oc "word\tseed\toutcome\tfull_update_or_error\tpc\tsp\tnzcv_bits\tx0_to_x30\tq0_to_q31\tprobe_bytes64_decimal\n";
  ignore(input_line ic);
  (try while true do
    let line = input_line ic in
    match String.split_on_char '\t' line with
    | word::"accepted"::_ ->
       let n = int_of_string ("0x" ^ word) in
       let raw = lazy (isa_generic_step n) in
       List.iter (fun seed ->
         let row = try isa_broad_row n (Lazy.force raw) seed with exn ->
           ["unresolved";isa_compact (Printexc.to_string exn);"";"";"";"";"";""] in
         Printf.fprintf oc "%s\t%d\t%s\n" word seed (String.concat "\t" row)) seeds;
       flush oc
    | _ -> ()
  done with End_of_file -> ());
  close_in ic; close_out oc;;

(* Every worker runs the original kernel in its own copy of the loaded
   process. The caller blocks in waitpid for every child and checks all exit
   codes before merging. No switch, model checkout or decoder is modified. *)
#directory "+unix";;
#load "unix.cma";;

let isa_broad_steps_serial = isa_broad_steps;;

let isa_parallel_table input_key output_key needed process decodes outfile =
  let nworkers = match Sys.getenv_opt "ISA_HOL_WORKERS" with
    | Some n -> max 1 (int_of_string n) | None -> 8 in
  if nworkers = 1 then process decodes outfile else
  let inputs = Array.init nworkers (fun _ -> Filename.temp_file "isa-hol-shard-" ".tsv")
  and outputs = Array.init nworkers (fun _ -> Filename.temp_file "isa-hol-out-" ".tsv") in
  Fun.protect ~finally:(fun () ->
    Array.iter Sys.remove inputs; Array.iter Sys.remove outputs) (fun () ->
    let ic = open_in decodes in
    let hdr = input_line ic and channels = Array.map open_out inputs in
    Array.iter (fun oc -> output_string oc (hdr ^ "\n")) channels;
    let order = ref [] and ctr = ref 0 in
    (try while true do
      let row = input_line ic in match input_key (String.split_on_char '\t' row) with
      | Some word ->
        output_string channels.(!ctr mod nworkers) (row ^ "\n");
        order := word::!order; incr ctr
      | _ -> ()
    done with End_of_file -> ());
    close_in ic; Array.iter close_out channels; flush_all();
    let children = Array.init nworkers (fun i -> match Unix.fork() with
      | 0 -> (try process inputs.(i) outputs.(i); exit 0
              with exn -> prerr_endline (Printexc.to_string exn); exit 1)
      | pid -> pid) in
    let statuses = Array.map (fun pid -> snd (Unix.waitpid [] pid)) children in
    let success = Unix.system "true" in
    if Array.exists (fun s -> s <> success) statuses then failwith "HOL shard failed";
    let rows = Hashtbl.create (!ctr * 2) and head = ref "" in
    Array.iter (fun file ->
      let ch = open_in file in head := input_line ch;
      (try while true do let row = input_line ch in
        let key = output_key (String.split_on_char '\t' row) in
        if Hashtbl.mem rows key then failwith "duplicate result row";
        Hashtbl.add rows key row
      done with End_of_file -> ()); close_in ch) outputs;
    let dest = open_out outfile in output_string dest (!head ^ "\n");
    List.iter (fun w -> List.iter (fun key -> output_string dest
      (Hashtbl.find rows key ^ "\n")) (needed w)) (List.rev !order);
    close_out dest);;

let isa_broad_steps decodes outfile seeds =
  isa_parallel_table
    (function word::"accepted"::_ -> Some word | _ -> None)
    (function word::seed::_ -> word,seed | _ -> failwith "bad execution row")
    (fun word -> List.map (fun seed -> word,string_of_int seed) seeds)
    (fun src dst -> isa_broad_steps_serial src dst seeds) decodes outfile;;

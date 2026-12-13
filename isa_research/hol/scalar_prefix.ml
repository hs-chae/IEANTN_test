(* Lift the three actually reached contiguous sections into one sparse native
   fetch table over the original, unmodified ELF text. *)
let isa_scalar_base = 0x400044;;
let isa_scalar_ranges = [0x400044,0x400270; 0x4005a0,0x4005d0; 0x4003a4,0x40040c];;
let isa_scalar_stop = 0x40040c;;

let isa_scalar_bytes elf a e =
  let ch = open_in_bin elf in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
    seek_in ch (0x1000+a-0x400000);
    Bytes.of_string(really_input_string ch (e-a)));;

let isa_scalar_clock = List.concat_map (fun (a,b) ->
  List.init ((b-a)/4) (fun i -> a+4*i)) isa_scalar_ranges @ [isa_scalar_stop];;

let isa_scalar_block elf name a b =
  define_word_list name (term_of_bytes (isa_scalar_bytes elf a b));;

let isa_scalar_exec elf all =
  let len = CONV_RULE (RAND_CONV (REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV))
    (AP_TERM `LENGTH:byte list->num` all) in
  let sparse = Array.make (0x4005d0-isa_scalar_base) None in
  List.iteri (fun i (a,b) ->
    let chunk = isa_scalar_block elf ("isa_scalar_part_" ^ string_of_int i) a b in
    let off = a-isa_scalar_base in
    let within = ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE all chunk off in
    let loaded = UNDISCH(REWRITE_RULE [ADD_CLAUSES] (SPEC_ALL within)) in
    let pc = if off=0 then `pc:num` else mk_binary "+" (`pc:num`,mk_small_numeral off) in
    Array.iteri (fun j entry -> match entry with
      | None -> ()
      | Some th ->
          let fetched = MATCH_MP (SPECL [`s:armstate`;pc] th) loaded in
          let merged = CONV_RULE (ONCE_DEPTH_CONV
              (REWR_CONV(GSYM ADD_ASSOC) THENC RAND_CONV NUM_ADD_CONV)) fetched in
          sparse.(off+j) <- Some(GENL [`s:armstate`;`pc:num`] (DISCH_ALL merged)))
      (snd (ARM_MK_EXEC_RULE chunk))) isa_scalar_ranges;
  len,sparse;;

let isa_scalar_signed_store = prove
 (`!x:int64. word_add x (word 18446744073709551600) = word_sub x (word 16)`,
  REWRITE_TAC[WORD_RULE `word_sub x y = word_add x (word_neg y)`] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

let isa_scalar_store_step execth subths sname termop strip_tac =
  GEN_STEP_TAC ARM_BASIC_STEP_TAC (REWRITE_TAC[isa_scalar_signed_store])
    aligned_bytes_loaded_update (fun _ _ -> ()) execth subths sname termop strip_tac;;

let isa_scalar_normal_steps =
  GEN_STEPS_TAC (GEN_SINGLE_STEP_TAC (GEN_VERBOSE_STEP_TAC isa_scalar_store_step) DISCARD_OLDSTATE_TAC);;

let isa_scalar_state_pats =
  List.map (fun c -> parse_term("read " ^ c ^ " s = y"))
    ("SP"::List.init 31 (fun i -> "X" ^ string_of_int i)) @
  [`read NF s`;`~read NF s`;`read ZF s`;`~read ZF s`;
   `read CF s`;`~read CF s`;`read VF s`;`~read VF s`;
   `read NF s = p`;`read ZF s = p`;`read CF s = p`;`read VF s = p`;
   `nonoverlapping (a:A word,b) (c,d)`;`aligned 16 (sp:int64)`];;

let isa_scalar_check_pc i =
  let expected = parse_term(Printf.sprintf "read PC s%d = word(pc + %d)"
    i (List.nth isa_scalar_clock i - isa_scalar_base)) in
  FIRST_ASSUM (fun th -> if aconv (concl th) expected then ALL_TAC
                          else failwith ("incoming PC at step " ^ string_of_int i));;

let isa_scalar_gap elf all =
  let bad = isa_decode 0xfc717a04 in
  let dead = isa_scalar_block elf "isa_scalar_dead_mc" isa_scalar_stop (isa_scalar_stop+4) in
  let within = ALIGNED_BYTES_LOADED_SUBPROGRAM_RULE all dead (isa_scalar_stop-isa_scalar_base) in
  let bytes = SPEC (rhs(concl dead)) BYTELIST_OF_NUM_OF_BYTELIST in
  let norm = REWRITE_CONV [LENGTH; num_of_bytelist] THENC
             DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV) in
  let bytes = CONV_RULE (LAND_CONV(COMB2_CONV (RAND_CONV norm) norm)) bytes in
  let fetch = CONV_RULE (ONCE_DEPTH_CONV WORD_VAL_CONV) (MATCH_MP ISA_FETCH_NONE bad) in
  let actual = REWRITE_RULE [bytes; GSYM dead] fetch in
  let at = prove
   (`!s pc. aligned_bytes_loaded s (word pc) isa_scalar_mc /\ read PC s = word(pc + 968)
            ==> !t. ~arm s t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC actual THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC within THEN ASM_REWRITE_TAC[]) in
  bad,at;;

let isa_scalar_trace elf output =
  let oc = open_out output in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
    output_string oc "completed_steps\tpc\tword\tstatus\taction\n";
    List.iteri (fun i a ->
      let n = Int32.to_int (Bytes.get_int32_le (isa_scalar_bytes elf a (a+4)) 0) land 0xffffffff in
      let rhs = rhs(concl(isa_decode n)) in
      match rhs with
      | Comb(Const("SOME",_),action) when i<177 ->
          Printf.fprintf oc "%d\t%08x\t%08x\taccepted\t%s\n" i a n (isa_action action)
      | Const("NONE",_) when i=177 ->
          Printf.fprintf oc "%d\t%08x\t%08x\trejected\tNONE\n" i a n
      | _ -> failwith ("scalar trace status at " ^ string_of_int i)) isa_scalar_clock);;

let isa_scalar_prefix elf output trace =
  let all = isa_scalar_block elf "isa_scalar_mc" isa_scalar_base 0x4005d0 in
  let exec = isa_scalar_exec elf all and bad,gap = isa_scalar_gap elf all in
  let target =
   `!pc (sp:int64). aligned 16 sp /\ nonoverlapping (word pc,1420) (word_sub sp (word 4304),4304) ==>
      ensures_n arm
       (\s. aligned_bytes_loaded s (word pc) isa_scalar_mc /\
            read PC s = word pc /\ read SP s = sp /\ read X0 s = sp /\ read X30 s = word 0x430018)
       (\s. read PC s = word (pc + 968) /\ (!t. ~arm s t))
       (\s t. T) (\s. 177)` in
  let step i = (if i<=151 then ARM_QUICKSTEPS_TAC exec isa_scalar_state_pats [i]
                else if i<=153 then ARM_STEPS_TAC exec [i]
                else isa_scalar_normal_steps exec [i]) THEN isa_scalar_check_pc i in
  let general = prove(target,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC(!simulation_precanon_thms) THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY step (1--177) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPECL [`s177:armstate`;`pc:num`] gap) THEN ASM_REWRITE_TAC[]) in
  let linked = SPECL [`0x400044`;`word 0x701070:int64`] general in
  let fit = prove(lhand(concl linked),
    REWRITE_TAC[aligned;DIMINDEX_64;NONOVERLAPPING_QFREE] THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[]) in
  let fixed = CONV_RULE (DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) (MP linked fit) in
  let oc = open_out output in
  Fun.protect ~finally:(fun () -> close_out oc) (fun () ->
    List.iter (isa_closed_row oc)
     ["ISA_SCALAR_CODE_LENGTH",fst exec;"ISA_SCALAR_UNSUPPORTED",bad;
      "ISA_SCALAR_GAP",gap;"ISA_SCALAR_EXACT_STEPS",general;"ISA_SCALAR_LINKED_EXACT_STEPS",fixed]);
  isa_scalar_trace elf trace;;

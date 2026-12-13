(* Link the first fifteen executable instructions to the first rejected word. *)
let isa_prefix_bytes elf =
  let ch = open_in_bin elf in
  seek_in ch 0x1000;
  let code = Bytes.of_string (really_input_string ch 64) in
  close_in ch;
  (* workload.py independently validates the PT_LOAD position and length. *)
  if Bytes.sub_string code 60 4 <> "\107\009\194\154" then failwith "unexpected UDIV bytes";
  Bytes.sub code 0 60;;

let isa_prefix_mc elf = define_word_list "isa_prefix_mc" (term_of_bytes (isa_prefix_bytes elf));;

let isa_prefix_proof elf =
  let pr = isa_prefix_mc elf in
  let exec = ARM_MK_EXEC_RULE pr in
  let statement =
   `!pc. ensures arm
       (\s. aligned_bytes_loaded s (word pc) isa_prefix_mc /\
            read PC s = word pc /\
            read X0 s = word 3273 /\
            read X1 s = word 89693 /\
            read X2 s = word 125 /\
            read X3 s = word 512)
       (\s. read PC s = word(pc + 60))
       (MAYCHANGE [PC;X0;X8;X9;X10;X11] ,, MAYCHANGE [NF;ZF;CF;VF] ,, MAYCHANGE [events])` in
  prove(statement, GEN_TAC THEN ARM_SIM_TAC exec (1--15) THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let isa_stuck_proof elf =
  let pr = isa_prefix_mc elf in
  let exec = ARM_MK_EXEC_RULE pr in
  let prefix_length = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (fst exec) in
  let target =
   `!pc tail. ensures arm
       (\s. aligned_bytes_loaded s (word pc)
             (APPEND isa_prefix_mc
               (APPEND (bytelist_of_num 4 (val (word 0x9ac2096b:int32))) tail)) /\
            read PC s = word pc /\ read X0 s = word 3273 /\
            read X1 s = word 89693 /\ read X2 s = word 125 /\ read X3 s = word 512)
       (\s. read PC s = word(pc + 60) /\ !t. ~(arm s t))
       (MAYCHANGE [PC;X0;X8;X9;X10;X11] ,, MAYCHANGE [NF;ZF;CF;VF] ,, MAYCHANGE [events])` in
  prove(target, REPEAT GEN_TAC THEN
    SIMP_TAC[aligned_bytes_loaded_append; prefix_length; LENGTH_BYTELIST_OF_NUM;
      EQT_ELIM (DIVIDES_CONV `4 divides 60`); DIVIDES_REFL; GSYM WORD_ADD] THEN
    ARM_SIM_TAC ~preprocess_tac:(FIRST_ASSUM(fun th ->
      if fst (strip_comb (concl th)) = `aligned_bytes_loaded` &&
         fst (strip_comb (rand (concl th))) = `bytelist_of_num`
      then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE [aligned_bytes_loaded; bytes_loaded] th))
      else failwith "not the fetched divide"))
      exec (1--15) THEN
    GEN_TAC THEN MATCH_MP_TAC (MATCH_MP ISA_FETCH_NONE (isa_decode 0x9ac2096b)) THEN
    ASM_REWRITE_TAC[aligned_bytes_loaded; bytes_loaded]);;

let isa_prefix_result elf out =
  let oc = open_out out in
  isa_closed_row oc ("ISA_PREFIX_MC",isa_prefix_mc elf);
  isa_closed_row oc ("ISA_PREFIX_AT_UDIV",isa_prefix_proof elf);
  isa_closed_row oc ("ISA_PREFIX_STUCK",isa_stuck_proof elf);
  close_out oc;;

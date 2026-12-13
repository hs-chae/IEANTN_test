(* The driver pins the entire ELF. The two PT_LOADs at offsets 0x1000/0x2000
   hold the producer at 0x400000 and its eight-byte constant at 0x420000. *)
let isa_folded_image elf =
  let ch = open_in_bin elf in
  let payload = Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
    seek_in ch 0x1000;
    let code = Bytes.of_string (really_input_string ch 12) in
    seek_in ch 0x2000;
    code,Bytes.of_string (really_input_string ch 8)) in
  let code,data = payload in
  let n = ref (num 0) in
  for i = 7 downto 0 do n := !n */ num 256 +/ num (Bytes.get_uint8 data i) done;
  define_word_list "isa_folded_mc" (term_of_bytes code),
  mk_comb (`word:num->int64`,mk_numeral !n);;

let isa_folded_producer elf output =
  let code,payload = isa_folded_image elf in
  let exec = ARM_MK_EXEC_RULE code in
  let generic = prove
   (`!pc (bits:int64) ret. ensures arm
      (\s. aligned_bytes_loaded s (word pc) isa_folded_mc /\
           read PC s = word pc /\ read X30 s = ret /\
           read (memory :> bytes64
             (word_add (word_and (word pc) (word 0xfffffffffffff000)) (word 0x20000))) s = bits)
      (\s. read PC s = ret /\ read Q0 s = word_zx bits)
      (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN ARM_SIM_TAC exec (1--3) THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[]) in
  let concrete = CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV)
    (SPECL [`0x400000`;payload] generic) in
  let out = open_out output in
  Fun.protect ~finally:(fun () -> close_out out) (fun () ->
    List.iter (isa_closed_row out) ["ISA_FOLDED_BYTES",code;
      "ISA_FOLDED_PRODUCER",generic; "ISA_FOLDED_ELF",concrete]);;

(* The strict producer encounters an undecodable word after one ADRP. *)
let isa_strict_nu_prefix elf output =
  let ch = open_in_bin elf in
  let code,n = Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
    seek_in ch 0x1000;
    let code = Bytes.of_string (really_input_string ch 4) in
    let next = Bytes.of_string (really_input_string ch 4) in
    code,Int32.to_int (Bytes.get_int32_le next 0)) in
  if n <> 0x1e6e1002 then failwith "unexpected strict nu word";
  let prefix = define_word_list "isa_strict_nu_mc" (term_of_bytes code) in
  let exec = ARM_MK_EXEC_RULE prefix in
  let length = CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (fst exec) in
  let target =
   `!pc tail. ensures arm
       (\s. aligned_bytes_loaded s (word pc)
             (APPEND isa_strict_nu_mc
               (APPEND (bytelist_of_num 4 (val (word 0x1e6e1002:int32))) tail)) /\
            read PC s = word pc)
       (\s. read PC s = word(pc + 4) /\ !t. ~(arm s t))
       (MAYCHANGE [PC;X8])` in
  let th = prove(target, REPEAT GEN_TAC THEN
    SIMP_TAC[aligned_bytes_loaded_append; length; LENGTH_BYTELIST_OF_NUM; DIVIDES_REFL; GSYM WORD_ADD] THEN
    ARM_SIM_TAC ~preprocess_tac:(FIRST_ASSUM(fun th ->
      if fst (strip_comb (concl th)) = `aligned_bytes_loaded` &&
         fst (strip_comb (rand (concl th))) = `bytelist_of_num`
      then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE [aligned_bytes_loaded; bytes_loaded] th))
      else failwith "not the second instruction"))
      exec [1] THEN
    GEN_TAC THEN MATCH_MP_TAC (MATCH_MP ISA_FETCH_NONE (isa_decode n)) THEN
    ASM_REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; GSYM WORD_ADD]) in
  let out = open_out output in
  Fun.protect ~finally:(fun () -> close_out out) (fun () ->
    List.iter (isa_closed_row out) ["ISA_STRICT_NU_PREFIX_BYTES",prefix; "ISA_STRICT_NU_STUCK",th]);;

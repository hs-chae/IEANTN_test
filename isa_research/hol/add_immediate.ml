(* All 16 scalar add/sub-immediate controls, every Rn/Rd and imm12.
   Adapt the proof structure of upstream decode_encode_ADD_rri64: the
   selected pattern and its bit-pattern premise are both HOL theorems. *)
let isa_add_pos = lazy(snd (bm_build_pos_tree (rhs (concl isa_decode_th))));;
let isa_add_imm sf op sets sh =
  let bit b k = if b then 1 lsl k else 0 in
  let base = 0x11000000 lor bit sf 31 lor bit op 30 lor bit sets 29 lor bit sh 22 in
  let r = if sf then "X" else "W" and sign = if op then "SUB" else "ADD" in
  let name = sign ^ (if sets then "S" else "") in
  let raw = parse_term (Printf.sprintf
    "word (%d + val (imm12:12 word) * 2 EXP 10 + val (n:5 word) * 2 EXP 5 + val (d:5 word)):int32" base) in
  let inst = parse_term (Printf.sprintf
    "SOME (arm_%s (%s d) (%sREG_SP n) (rvalue (word %s)))"
    name (r ^ (if sets then "REG'" else "REG_SP")) r
    (if sh then "(val (imm12:12 word) * 2 EXP 12)" else "(val (imm12:12 word))")) in
  let statement = mk_eq(mk_comb(`decode`,raw),inst) in
  let leaf = hd (snd (snd (get_dt
    (Array.init 32 (fun i -> Some (base land (1 lsl i) <> 0))) (Lazy.force isa_add_pos)))) in
  let b x = if x then `T` else `F` in
  let pat = (DISCH_ALL o CONV_RULE (ONCE_DEPTH_CONV let_CONV) o REWRITE_RULE [arm_addop] o
    INST [b sf,`sf:bool`; b sets,`S:bool`; b op,`op:bool`; b sh,`sh:bool`] o
    TRANS (SPEC raw decode)) (INST [raw,isa_var] leaf) in
  let th = prove(statement, MATCH_MP_TAC pat THEN
    MAP_EVERY SPEC_TAC [`imm12:12 word`,`imm12:12 word`;
      `d:5 word`,`d:5 word`;`n:5 word`,`n:5 word`] THEN
    REWRITE_TAC[FORALL_VAL_GEN; VAL_WORD; CONSPAT_pat_set; NILPAT_pat_set; word1; bitval] THEN
    CONV_TAC (DEPTH_CONV UNWIND_CONV THENC ONCE_DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) THEN
    IMP_REWRITE_TAC[MOD_LT] THEN ARITH_TAC) in
  Printf.sprintf "ISA_RAW_%s%s_IMM_%d" name (if sf then "64" else "32") (if sh then 12 else 0),
  GEN_ALL th;;

let isa_all_add_imm outfile =
  let oc = open_out outfile in
  for v = 0 to 15 do
    let b n = v land (1 lsl n) <> 0 in
    isa_closed_row oc (isa_add_imm (b 3) (b 2) (b 1) (b 0)); flush oc
  done;
  close_out oc;;

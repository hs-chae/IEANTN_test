(* Reify the complete kernel conclusion. Each port is a closed original HOL
   expression at one exact type. The input and output directions are separate. *)
let closure_physical_state = `:armstate`;;
let closure_physical_types =
 ["STATE",`:armstate`; "W64",`:int64`; "W32",`:int32`; "W128",`:int128`; "W8",`:8 word`;
  "W5",`:5 word`; "W4",`:4 word`; "INT",`:int`; "NAT",`:num`;
  "W3",`:3 word`; "W2",`:2 word`; "W9",`:9 word`; "W12",`:12 word`; "W16",`:int16`; "EVENT",type_of `EventStore(word 0:int64,8)`; "ADDRSIZE",`:int64#num`;
  "HIST", type_of `read events (s:armstate)`];;

let closure_physical_ports =
 ["PUTV",`\i:5 word. write (element i):(int128->(5 word->int128)->5 word->int128)`;
  "LOW64V",`word_zx:int128->int64`; "ZX64V",`word_zx:int64->int128`;
  "READ64MAP",`\a:int64. read(bytes64 a):(int64->byte)->int64`;
  "READ128MAP",`\a:int64. read(bytes128 a):(int64->byte)->int128`;
  "WRITE64MAP",`\a:int64. write(bytes64 a):int64->(int64->byte)->int64->byte`;
  "WRITE128MAP",`\a:int64. write(bytes128 a):int128->(int64->byte)->int64->byte`;
  "SX32W",`word_sx:int32->int64`; "VAL9",`val:9 word->num`; "SX9",`word_sx:9 word->int64`; "FALSE",`F`; "AND32",`word_and:int32->int32->int32`; "ZX12",`word_zx:12 word->int64`; "ZX8D",`word_zx:byte->int32`; "ZX16D",`word_zx:int16->int32`;
  "SX8W",`word_sx:byte->int64`; "SX8D",`word_sx:byte->int32`;
  "SX16W",`word_sx:int16->int64`; "SX16D",`word_sx:int16->int32`;
  "LOW8D",`word_zx:int32->byte`; "LOW16D",`word_zx:int32->int16`;
  "READ8MAP",`\a:int64. read(bytes8 a):(int64->byte)->byte`;
  "READ16MAP",`\a:int64. read(bytes16 a):(int64->byte)->int16`;
  "WRITE8MAP",`\a:int64. write(bytes8 a):byte->(int64->byte)->int64->byte`;
  "WRITE16MAP",`\a:int64. write(bytes16 a):int16->(int64->byte)->int64->byte`; "VAL12",`val:12 word->num`; "STEP",`arm`; "AND",`(/\)`; "IMP",`(==>)`; "MOD",`(MOD)`;
  "WORD64",`word:num->int64`; "WORD8",`word:num->8 word`; "WORD5",`word:num->5 word`;
  "SHFLANE",`closure_simd_lane`; "WORD128",`word:num->int128`; "ADD5",`word_add:5 word->5 word->5 word`; "PLUS",`word_add:int64->int64->int64`; "VAL",`val:int64->num`; "IVAL",`ival:int64->int`;
  "IADD",`(+):int->int->int`; "ISUB",`(-):int->int->int`; "IMUL",`(*):int->int->int`;
  "NMUL",`(*):num->num->num`; "NDIV",`(DIV)`; "INTN",`(&):num->int`;
  "PC",`read PC`; "GPRS",`read registers`; "VECS",`read simdregisters`;
  "NZCV",`read flags`; "BYTES",`read memory`; "HISTORY",`read events`;
  "RECORD",`armstate_RECORD`; "PUT",`\i:5 word. write (element i):(int64->(5 word->int64)->5 word->int64)`;
  "SUM",`closure_word64_sum`; "INTEGER",`closure_integer_word:int->int64->bool`;
  "WORD32",`word:num->int32`; "VAL5",`val:5 word->num`; "VAL32",`val:int32->num`; "IVAL32",`ival:int32->int`;
  "NADD",`(+):num->num->num`; "NPOW",`(EXP)`; "IDIV",`(div):int->int->int`; "IPOW",`(pow):int->num->int`;
  "WIDEN",`word_zx:int32->int64`; "NARROW",`word_zx:int64->int32`; "INTEGER32",`closure_integer_word:int->int32->bool`;
  "IFZRWORD",`\i:5 word. COND (i=word 31):int64->int64->int64`;
  "IFZRREGS",`\i:5 word. COND (i=word 31):(5 word->int64)->(5 word->int64)->5 word->int64`;
  "GUARDED",`\p q. if p then q else T`; "ZX2",`word_zx:2 word->int64`; "VAL2",`val:2 word->num`;
  "BUS4",`closure_bus:(2 word->int64)->(2 word->byte)->(int64->byte)->(int64->byte)->bool`;
  "RX4",`read X4`; "RX0",`read X0`; "RX11",`read X11`;
  "DIVIDES",`(divides):num->num->bool`; "SHL",`word_shl:int64->num->int64`;
  "ZX3",`word_zx:3 word->int64`; "VAL3",`val:3 word->num`; "LIMB",`limb`;
  "PAIR",`(,):int64->num->int64#num`; "STORE",`EventStore:int64#num->64 address_uarch_event`;
  "LOAD",`EventLoad:int64#num->64 address_uarch_event`;
  "CONS",`CONS:64 address_uarch_event->(64 address_uarch_event)list->(64 address_uarch_event)list`;
  "BUS8",`closure_bus:(3 word->int64)->(3 word->byte)->(int64->byte)->(int64->byte)->bool`;
  "MOVE",`closure_move_at:(int64->bool)->(int64->bool)->(int64->int64->(int64->byte)->bool)->(int64->int64->int64->(int64->byte)->armstate)->armstate->int64->int64->int64->(int64->byte)->bool`;
  "FRAME",`closure_frame:int64->int64->armstate->armstate->bool`];;

let rec closure_physical_ty t =
  if t=bool_ty then ["P"] else if can dest_fun_ty t then
    let a,b=dest_fun_ty t in "F"::(closure_physical_ty a @ closure_physical_ty b)
  else [fst(find(fun (_,ty)->ty=t) closure_physical_types)];;

let rec closure_physical_expr env t =
  if is_numeral t then ["N";string_of_num(dest_numeral t)] else
  try let label,_=find(fun (_,p)->aconv p t) closure_physical_ports in ["C";label]
  with Failure _ ->
  match t with
  | Var _ -> ["V";string_of_int(index t env)]
  | Const("=",ty) -> "E"::closure_physical_ty(fst(dest_fun_ty ty))
  | Const(("!"|"?") as n,ty) ->
      (if n="!" then "Q" else "X")::closure_physical_ty(fst(dest_fun_ty(fst(dest_fun_ty ty))))
  | Comb(Comb(Comb(Const("COND",_),p),q),Const("T",_)) ->
      "A"::"A"::"C"::"GUARDED"::(closure_physical_expr env p @ closure_physical_expr env q)
  | Comb(Const("COND",_),Comb(Comb(Const("=",_),i),v)) when type_of i=`:5 word` && aconv v `word 31:5 word` ->
      let out=if type_of t=`:int64->int64->int64` then "IFZRWORD"
              else if type_of t=`:(5 word->int64)->(5 word->int64)->5 word->int64` then "IFZRREGS"
              else failwith "unsupported destination type in conditional" in
      "A"::"C"::out::closure_physical_expr env i
  | Comb(Const(("read"|"write") as op,_),Comb(Const(("bytes8"|"bytes16"|"bytes64"|"bytes128") as span,_),a)) ->
      let label=String.uppercase_ascii op ^ String.sub span 5 (String.length span - 5) ^ "MAP" in
      "A"::"C"::label::closure_physical_expr env a
  | Comb(Const("write",_),Comb(Const("element",_),i)) ->
      let port=if type_of t=`:int128->(5 word->int128)->5 word->int128` then "PUTV" else "PUT" in
      "A"::"C"::port::closure_physical_expr env i
  | Comb(f,x) -> "A"::(closure_physical_expr env f @ closure_physical_expr env x)
  | Abs(v,b) -> "L"::(closure_physical_ty(type_of v) @ closure_physical_expr(v::env)b)
  | _ -> failwith("unknown physical primitive "^string_of_term t);;

let rec closure_physical_read_ty = function
  | "P"::more -> bool_ty,more
  | "F"::more -> let a,m=closure_physical_read_ty more in
                 let b,m=closure_physical_read_ty m in mk_fun_ty a b,m
  | n::more -> assoc n closure_physical_types,more
  | [] -> failwith "truncated physical type";;

let rec closure_physical_read env = function
  | "N"::n::more -> mk_numeral(num_of_string n),more
  | "V"::i::more -> el (int_of_string i) env,more
  | "C"::op::more -> assoc op closure_physical_ports,more
  | ("E"|"Q"|"X" as op)::more ->
      let ty,m=closure_physical_read_ty more in
      mk_const((if op="E" then "=" else if op="Q" then "!" else "?"),[ty,`:A`]),m
  | "A"::more -> let f,m=closure_physical_read env more in
                 let x,m=closure_physical_read env m in mk_comb(f,x),m
  | "L"::more -> let ty,m=closure_physical_read_ty more in
                 let v=mk_var("v"^string_of_int(length env),ty) in
                 let b,m=closure_physical_read(v::env)m in mk_abs(v,b),m
  | _ -> failwith "truncated physical expression";;

let closure_physical_roots =
 ["umulh",CLOSURE_PRIME_UMULH_STEP; "madd",CLOSURE_PRIME_MADD_STEP; "msub",CLOSURE_PRIME_MSUB_STEP];;
let CLOSURE_PHYSICAL_FIXED_REGISTERS = prove
 (`(!s. read X0 s = read registers s (word 0)) /\
   (!s. read X4 s = read registers s (word 4)) /\
   (!s. read X11 s = read registers s (word 11))`,
  REWRITE_TAC[X0;X4;X11;XREG;ARITH;READ_COMPONENT_COMPOSE;READ_ELEMENT]);;
let closure_memory_formula_roots = ["siteStr",CLOSURE_SITE_STR_TOTAL;"siteLdr",CLOSURE_SITE_LDR_TOTAL];;
let CLOSURE_PHYSICAL_GUARDED = prove (`!p q. (if p then q else T) <=> (p ==> q)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let closure_memory_family_formula_roots =
 ["xstr0",CLOSURE_FAMILY_STR0_TOTAL;"xstr3",CLOSURE_FAMILY_STR3_TOTAL;
  "xldr0",CLOSURE_FAMILY_LDR0_TOTAL;"xldr3",CLOSURE_FAMILY_LDR3_TOTAL;
  "wstr0",CLOSURE_FAMILY_WSTR0_TOTAL;"wstr2",CLOSURE_FAMILY_WSTR2_TOTAL;
  "wldr0",CLOSURE_FAMILY_WLDR0_TOTAL;"wldr2",CLOSURE_FAMILY_WLDR2_TOTAL];;
let closure_multiply_formula_roots = List.combine
  ["wmadd";"wmsub";"xmadd";"xmsub";"hu";"hs";"umaddl";"umsubl"] (Array.to_list closure_multiply_totals);;
let closure_physical_write_roots roots path =
  let oc=open_out_bin path in
  List.iter(fun (label,th) -> if hyp th<>[] then failwith "open input theorem";
    Printf.fprintf oc "%s %s\n" label (String.concat " " (closure_physical_expr [] (concl th))))
    roots;
  close_out oc;;
let closure_physical_write = closure_physical_write_roots closure_physical_roots;;

(* Check each Lean literal against the original proof by kernel conversion and
   EQ_MP. A reused port at a different source type fails at mk_comb. *)
let closure_physical_check_roots roots path =
  let ic=open_in path in
  let expect s=if input_line ic<>s then failwith "unexpected physical-token syntax" in
  expect "namespace HOLBridge.Physical";
  let imported=List.map(fun(label,native) ->
    let line=input_line ic and prefix="def "^label^"Tokens : List String := [" in
    let p=String.length prefix and n=String.length line in
    if n<=p || String.sub line 0 p<>prefix || line.[n-1]<>']' then failwith "bad physical literal";
    let unquote x =
      let n=String.length x in
      if n<3 || x.[0]<>'"' || x.[n-1]<>'"' then failwith "bad physical token";
      let token=String.sub x 1 (n-2) in
      String.iter(fun c->if not(c>='A' && c<='Z' || c>='0' && c<='9') then failwith "invalid physical character") token;
      token in
    let parsed=List.map unquote (String.split_on_char ',' (String.sub line p (n-p-1))) in
    let abstracted,tail=closure_physical_read [] parsed in
    if tail<>[] then failwith "trailing physical syntax";
    let eq=CONV_RULE (RAND_CONV (DEPTH_CONV BETA_CONV)) (REFL abstracted) in
    let root=EQ_MP (SYM eq) native in
    if hyp root<>[] then failwith "open source formula"; root) roots in
  expect "end HOLBridge.Physical";
  (try ignore(input_line ic); failwith "extra physical root" with End_of_file -> ());
  close_in ic;imported;;

let closure_physical_check = closure_physical_check_roots closure_physical_roots;;

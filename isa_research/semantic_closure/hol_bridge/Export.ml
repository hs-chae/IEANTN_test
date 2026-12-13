(* Closed equality/lambda fragment. Construct a kernel proof at every unfolded
   constant, application and binder. No rewriting theorem or foreign assertion
   is supplied as an axiom. The certificates are in typed prefix de Bruijn form. *)
let closure_definitions = List.map (fun th -> fst(dest_const(lhs(concl th))),th)
  (definitions());;

let rec closure_expand tm = match tm with
  | Const("=",_) | Var _ -> REFL tm
  | Const(n,_) ->
      let def = assoc n closure_definitions in
      let specialized = INST_TYPE (type_match (type_of(lhs(concl def))) (type_of tm) []) def in
      if not(aconv (lhs(concl specialized)) tm) then failwith "wrong defining constant";
      TRANS specialized (closure_expand (rhs(concl specialized)))
  | Comb(f,x) -> MK_COMB (closure_expand f,closure_expand x)
  | Abs(v,b) -> ABS v (closure_expand b);;

let rec closure_ty = function
  | Tyvar "STATE" -> failwith "reserved type name"
  | Tyapp("armstate",[]) -> ["X";"STATE"]
  | Tyvar v -> ["X";v]
  | Tyapp("bool",[]) -> ["B"]
  | Tyapp("fun",[a;b]) -> "F"::(closure_ty a @ closure_ty b)
  | _ -> failwith "unsupported HOL type";;
let rec closure_encode vs = function
  | Var _ as v -> ["V";string_of_int(index v vs)]
  | Const("=",t) -> "E"::closure_ty(fst(dest_fun_ty t))
  | Comb(f,x) -> "A"::(closure_encode vs f @ closure_encode vs x)
  | Abs(v,b) -> "L"::(closure_ty (type_of v) @ closure_encode (v::vs) b)
  | _ -> failwith "non-primitive residual constant";;

let closure_roots = ["seq",",,";"subsumed","subsumed";"cell","closure_cell";"bus","closure_bus";
                     "nop","arm_NOP";"bti","arm_BTI";"digit","closure_digit";"frame","closure_frame";
                     "ripple","closure_ripple";"finish","closure_finish";"move","closure_move_at"];;
let closure_term name = lhs(concl(assoc name closure_definitions));;
let closure_write path =
  let oc = open_out path in
  List.iter(fun (key,name) ->
    let th = closure_expand(closure_term name) in
    Printf.fprintf oc "%s %s\n" key (String.concat " " (closure_encode [] (rhs(concl th))))
  ) closure_roots; close_out oc;;

let rec closure_read_ty = function
  | "X"::"STATE"::rest -> `:armstate`,rest
  | "X"::v::rest -> mk_vartype v,rest
  | "B"::rest -> bool_ty,rest
  | "F"::rest -> let a,r = closure_read_ty rest in
                 let b,r = closure_read_ty r in mk_fun_ty a b,r
  | _ -> failwith "bad type";;
let rec closure_read_tm vs = function
  | "V"::i::rest -> el (int_of_string i) vs,rest
  | "E"::rest -> let a,r = closure_read_ty rest in mk_const("=", [a, `:A`]),r
  | "A"::rest -> let f,r = closure_read_tm vs rest in
                 let x,r = closure_read_tm vs r in mk_comb(f,x),r
  | "L"::rest -> let a,r = closure_read_ty rest in
                 let v = mk_var("v" ^ string_of_int(length vs),a) in
                 let b,r = closure_read_tm (v::vs) r in mk_abs(v,b),r
  | _ -> failwith "bad term";;

let closure_check path =
  let ic = open_in path in
  let roots = List.map (fun (key,name) ->
    match String.split_on_char ' ' (input_line ic) with
    | k::tokens when k = key ->
       let ast,extra = closure_read_tm [] tokens in
       if extra <> [] then failwith "trailing syntax";
       let th = TRANS (closure_expand(closure_term name)) (REFL ast) in
       if hyp th <> [] then failwith "open defining equation"; th
    | _ -> failwith "missing or reordered root") closure_roots in
  (try ignore(input_line ic); failwith "extra root" with End_of_file -> ());
  close_in ic; roots;;

(* Read the *same* list literals imported by the Lean kernel. The concrete
   grammar admits only uppercase one-letter names and unsigned de Bruijn
   integers. No embedded Lean expression, quotation or escape is accepted. *)
let closure_check_lean_tokens path =
  let ic = open_in path in
  let expect s = if input_line ic <> s then failwith "unexpected Lean syntax" in
  expect "namespace HOLBridge";
  let roots = List.map (fun (key,name) ->
    let line = input_line ic and prefix = "def " ^ key ^ "Tokens : List String := [" in
    let n = String.length line and p = String.length prefix in
    if n <= p || String.sub line 0 p <> prefix || line.[n-1] <> ']' then
      failwith "missing literal";
    let unquote x =
      let z = String.length x in
      if z < 3 || x.[0] <> '"' || x.[z-1] <> '"' then failwith "bad token";
      let s = String.sub x 1 (z-2) in
      String.iter (fun c -> if not (c >= 'A' && c <= 'Z' || c >= '0' && c <= '9')
                             then failwith "non-fragment token") s;
      s in
    let tokens = List.map unquote (String.split_on_char ',' (String.sub line p (n-p-1))) in
    let ast,extra = closure_read_tm [] tokens in
    if extra <> [] then failwith "trailing tokens";
    let th = TRANS (closure_expand(closure_term name)) (REFL ast) in
    if hyp th <> [] then failwith "open definition"; th) closure_roots in
  expect "end HOLBridge";
  (try ignore(input_line ic); failwith "extra declaration" with End_of_file -> ());
  close_in ic; roots;;

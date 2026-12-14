(* Pick the exact native byte guard and successor formula from each full
   original theorem. The ML construction defines syntax. Its output is checked
   below against each of the eight original kernel theorems. *)
let closure_memory_root = new_definition
 `closure_memory_root c <=>
   !s t:armstate. FST c s ==> (arm s t <=> SND c s t)`;;

let closure_memory_arms = List.map (fun (label,th) ->
  match strip_forall (concl th) with
  | [n;m;d;s;t],body ->
    let guard,eq = dest_imp body in
    let pair = mk_pair(mk_abs(s,guard),list_mk_abs([s;t],rhs eq)) in
    let goal = list_mk_forall([n;m;d],mk_comb(`closure_memory_root`,pair)) in
    let closed = prove(goal,REPEAT GEN_TAC THEN
      REWRITE_TAC[closure_memory_root;FST;SND] THEN
      MATCH_ACCEPT_TAC (SPECL [n;m;d] th)) in
    label,(pair,closed)
  | _ -> failwith "wrong register-offset quantification")
  closure_memory_family_formula_roots;;

let closure_memory_pick =
  let w = `w:bool` and b = `b:bool` and k = `k:bool` in
  let pair label = fst (assoc label closure_memory_arms) in
  let choose flag yes no = mk_cond(flag,yes,no) in
  let row prefix shift = choose b
    (choose k (pair(prefix^"ldr"^shift)) (pair(prefix^"ldr0")))
    (choose k (pair(prefix^"str"^shift)) (pair(prefix^"str0"))) in
  let body = choose w (row "x" "3") (row "w" "2") in
  let args = [w;b;k;`n:5 word`;`m:5 word`;`d:5 word`] in
  let head = mk_var("closure_memory_pick",
    itlist (fun x ty -> mk_fun_ty (type_of x) ty) args (type_of body)) in
  new_definition(mk_eq(list_mk_comb(head,args),body));;

let CLOSURE_MEMORY_PICK_CHECKED = prove
 (`!w b k n m d. closure_memory_root (closure_memory_pick w b k n m d)`,
  REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`w:bool`;`b:bool`;`k:bool`] THEN
  REWRITE_TAC (closure_memory_pick::List.map (fun (_,(_,th))->th) closure_memory_arms));;

(* The relation flag selects native arm itself, or the full projected formula.
   Every fetch guard is checked against the current state of the path. *)
let closure_memory_path = new_recursive_definition list_RECURSION
 `(closure_memory_path native [] (s:armstate) t <=> t=s) /\
  (closure_memory_path native (CONS c cs) s t <=>
   FST c s /\ ?u. (if native then arm s u else SND c s u) /\
                   closure_memory_path native cs u t)`;;

let CLOSURE_MEMORY_PATH_CONGR = prove
 (`!cs. ALL closure_memory_root cs ==>
    !s t. closure_memory_path T cs s t <=> closure_memory_path F cs s t`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL;closure_memory_path] THEN
  REWRITE_TAC[closure_memory_root] THEN ASM_MESON_TAC[]);;

let CLOSURE_MEMORY_FETCHED_PATH = prove
 (`!w b k n m d (ops:A list) s t.
    let cs = MAP (\x. closure_memory_pick (w x) (b x) (k x) (n x) (m x) (d x)) ops in
    closure_memory_path T cs s t <=> closure_memory_path F cs s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  W(fun (_,goal) -> MP_TAC (ISPEC (el 1 (snd(strip_comb(lhs goal)))) CLOSURE_MEMORY_PATH_CONGR)) THEN
  REWRITE_TAC[ALL_MAP;o_DEF;CLOSURE_MEMORY_PICK_CHECKED;ALL_T] THEN MESON_TAC[]);;

(* At the concrete discarded-load site the data destination is the zero
   register. The native theorem still contains all eight load lanes. *)
let CLOSURE_DISCARDED_LOAD =
  CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV THENC DEPTH_CONV NUM_RED_CONV)
    (SPECL [`word 0:5 word`;`word 31:5 word`;`word 31:5 word`] CLOSURE_FAMILY_LDR0_TOTAL);;

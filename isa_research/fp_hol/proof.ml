let fp_range a n b m =
  let tm = parse_term(Printf.sprintf
   "nonoverlapping_modulo (2 EXP 64) (%d,%d) (%d,%d)" a n b m) in
  prove(tm,MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN CONV_TAC NUM_REDUCE_CONV);;

let fp_addresses = map (fun i -> 0x420000+16*i,16) (0--7) @
  map (fun i -> 0x440000+16*i,(if i=8 then 8 else 16)) (0--8);;

let fp_disjoint = flat (map (fun (a,n) ->
  mapfilter (fun (b,m) -> if a<>b then fp_range a n b m else failwith "same") fp_addresses
  ) fp_addresses);;

let fp_tac =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC fp_disjoint THEN ARM_SIM_TAC fp_fft_ex (1--26);;

let fp_store_orthogonality = map (fun i ->
 let x = 0x440000+32*i in
 let t = parse_term (Printf.sprintf
   "orthogonal_components (memory :> bytes128 (word %d)) (memory :> bytes128 (word %d))" x (x+16)) in
 ORTHOGONAL_COMPONENTS_RULE (NONOVERLAPPING_DRIVERS fp_disjoint,[]) t) (0--3);;
let fp_store_orthogonality = fp_store_orthogonality @
  map (ONCE_REWRITE_RULE[ORTHOGONAL_COMPONENTS_SYM]) fp_store_orthogonality;;
let fp_cache_base = !orthogonal_components_conv_custom_cache;;
let fp_stp_cache (x,y,default) =
 let t = list_mk_icomb "orthogonal_components" [x;y] in
 try Some(find (fun th -> aconv (concl th) t) fp_store_orthogonality)
 with Failure _ -> fp_cache_base (x,y,default);;

let fp_fft_transfer =
  let prior = !orthogonal_components_conv_custom_cache in
  Fun.protect ~finally:(fun () -> orthogonal_components_conv_custom_cache := prior)
    (fun () -> orthogonal_components_conv_custom_cache := fp_stp_cache;
               prove(fp_fft_goal,fp_tac));;

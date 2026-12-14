let () = List.iter (fun (a,b) ->
  let q = Q.make (Z.of_int a) (Z.of_int b) in
  Printf.printf "%d/%d down=%s up=%s trunc=%s\n" a b
    (Z.to_string (Primops.prim_round_down_real q))
    (Z.to_string (Primops.prim_round_up_real q))
    (Z.to_string (Primops.prim_round_tozero_real q)))
  [(-3,2);(-1,2);(-4,2);(0,1);(3,2)]

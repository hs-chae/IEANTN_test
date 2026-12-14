let () =
  let q = Q.make (Z.of_int (-3)) (Z.of_int 2) in
  let down = Value.eval_prim "round_down_real" [] [Value.VReal q]
  and up = Value.eval_prim "round_up_real" [] [Value.VReal q] in
  let expect n = function
    | Some (Value.VInt z) when Z.equal z (Z.of_int n) -> ()
    | _ -> failwith "wrong selected primitive" in
  expect 2 down;
  expect (-1) up;
  assert (Value.eval_prim "round_down_real" [] [Value.VInt Z.one] = None);
  assert (Value.eval_prim "round_down_real" [Value.VInt Z.one] [Value.VReal q] = None);
  assert (Value.eval_prim "not_a_rounding_primitive" [] [Value.VReal q] = None);
  print_endline "Actual Value.eval_prim: -3/2 -> down +2, up -1; wrong types, type arguments and name -> None."

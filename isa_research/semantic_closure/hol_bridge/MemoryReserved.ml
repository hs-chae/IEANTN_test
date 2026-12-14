(* These two disjoint effective dispatch regions implement neither the
   immediate nor register-offset memory instructions in the native model. *)
let closure_memory_reserved_roots =
  List.map (fun (name,mask,value) ->
    name,snd(closure_register_negative mask value))
    ["unusedImm9",0x3f200c00,0x38000800;
     "unusedReg",0x3f200400,0x38200400];;

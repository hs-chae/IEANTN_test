(* Original s2n instruction relation under a four-byte little-endian fetch.
   The masks are also checked directly against the pinned Arm source diagrams. *)
let closure_fp_absent_masks =
  ["scalarAdd", 0xff20fc00, 0x1e202800;
   "scalarSub", 0xff20fc00, 0x1e203800;
   "scalarMul", 0xff20fc00, 0x1e200800;
   "scalarDiv", 0xff20fc00, 0x1e201800;
   "vectorAdd", 0xbfa0fc00, 0x0e20d400;
   "halfAdd", 0xbfe0fc00, 0x0e401400;
   "vectorMul", 0xbfa0fc00, 0x2e20dc00;
   "halfMul", 0xbfe0fc00, 0x2e401c00;
   "immediate", 0xff201fe0, 0x1e201000;
   "signalingCompare", 0xff20fc17, 0x1e202010];;
let closure_fp_absent_roots =
  List.map (fun (name,mask,value) ->
    let _,proof = closure_register_negative mask value in name,proof)
    closure_fp_absent_masks;;

(* The reached FCSEL at 0x400148 is supported by this original decoder. Widening
   the negative support claim to its class must fail inside the native prover. *)
let closure_fp_positive = isa_decode 0x1e614c41;;
let () = match rhs(concl closure_fp_positive) with
  | Comb(Const("SOME",_),_) when hyp closure_fp_positive=[] -> ()
  | _ -> failwith "original FCSEL positive control failed";;
let () =
  let refused = try ignore(isa_reject_cube 0xff20fc00 (0x1e614c41 land 0xff20fc00)); false
                with Not_found | Failure _ -> true in
  if not refused then failwith "accepted a negative cube containing native FCSEL";;

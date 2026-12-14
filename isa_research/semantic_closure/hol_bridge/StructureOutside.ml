(* Complete original no-match part of the Linux AdvSIMD structure selectors.
   Size and all physical Rt/Rn assignments remain free. The last five masks
   take the first zero in Rm, excluding only the post-immediate sentinel 31. *)
let closure_structure_outside_masks =
  let base = 0xbf200000 and value = 0x0c000000 in
  let op (name,m,v) = name,base lor (m lsl 12),value lor (v lsl 12) in
  List.map op ["structCtoF",12,12;"structOneNine",7,1;"structThreeEleven",7,3;
               "structFive",15,5;"structZero",15,0] @
  ["structDPair",base lor 0x4000f000,value lor 0xa000;
   "structTripleNoPost",base lor 0x0080f000,value lor 0x4000] @
  List.init 5 (fun i ->
    let field = (1 lsl (i+1))-1 and bits = (1 lsl i)-1 in
    "structPairRm"^string_of_int i,base lor 0x0080f000 lor (field lsl 16),
       value lor 0x00808000 lor (bits lsl 16));;
let closure_structure_outside_roots = List.map (fun (name,mask,value) ->
  name,snd(closure_register_negative mask value)) closure_structure_outside_masks;;

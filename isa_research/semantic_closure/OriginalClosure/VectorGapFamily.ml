(* All AdvSIMD three-same opcodes with opcode[4:3]=11. The pinned s2n
   decoder returns NONE even on fully aligned, executable workload words. *)
let closure_vector_gap_roots =
  let _,rule = closure_register_negative 0x9f20c400 0x0e20c400 in
  ["threeSameFP",rule];;

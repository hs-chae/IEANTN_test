import RegisterGridEntries
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.RegisterPartition
  let fields := `HOLBridge.RegisterGrid
  let n := `HOLBridge.Physical.RegisterNarrow
  let checks := ([`all_roots,`gap_fields,`slot_fields,`narrow_total,`narrow_comparison,`comparison,`fetched_comparison,
      `byte_scale,`byte_scale_outcome,`matched_entries,`observations,`counts].map (row ++ ·)) ++
    ([`fields,`complete,`decode_word,`fullStep,`fullTrace].map (fields ++ ·)) ++
    ([`exact_original,`exact_wires,`outcome_iff].map (n ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`all_roots,`gap_fields,`narrow_total,`narrow_comparison,`rejected_original].map (row ++ ·)) ++
      ([`complete,`decode_word,`fullStep].map (fields ++ ·)) ++ ([`exact_original,`exact_wires,`outcome_iff].map (n ++ ·)) ++
      ([`rBstoreUXTWS0_structure,`rBstoreUXTWS1_structure,`rBstoreXS0_structure,`rBstoreSXTWS0_structure,
       `rBstoreSXTWS1_structure,`rBloadUXTWS0_structure,`rBloadUXTWS1_structure,`rBloadXS0_structure,
       `rBloadSXTWS0_structure,`rBloadSXTWS1_structure,`rBsignedXUXTWS0_structure,`rBsignedXUXTWS1_structure,
       `rBsignedXXS0_structure,`rBsignedXXS1_structure,`rBsignedXSXTWS0_structure,`rBsignedXSXTWS1_structure,
       `rBsignedWUXTWS0_structure,`rBsignedWUXTWS1_structure,`rBsignedWXS0_structure,`rBsignedWXS1_structure,
       `rBsignedWSXTWS0_structure,`rBsignedWSXTWS1_structure,`rHstoreUXTWS0_structure,`rHstoreUXTWS1_structure,
       `rHstoreXS0_structure,`rHstoreXS1_structure,`rHstoreSXTWS0_structure,`rHstoreSXTWS1_structure,
       `rHloadUXTWS0_structure,`rHloadUXTWS1_structure,`rHloadXS0_structure,`rHloadXS1_structure,
       `rHloadSXTWS0_structure,`rHloadSXTWS1_structure,`rHsignedXUXTWS0_structure,`rHsignedXUXTWS1_structure,
       `rHsignedXXS0_structure,`rHsignedXXS1_structure,`rHsignedXSXTWS0_structure,`rHsignedXSXTWS1_structure,
       `rHsignedWUXTWS0_structure,`rHsignedWUXTWS1_structure,`rHsignedWXS0_structure,`rHsignedWXS1_structure,
       `rHsignedWSXTWS0_structure,`rHsignedWSXTWS1_structure,`xstr0_structure,`xstr3_structure,
       `xldr0_structure,`xldr3_structure,`wstr0_structure,`wstr2_structure,
       `wldr0_structure,`wldr2_structure,`badOption_structure,`xSigned_structure,
       `wideWIndex_structure,`wideSignedOp_structure,`byteXScale_structure].map (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `observations) [row ++ `narrow_total,fields ++ `fullTrace] []
  ISAConsumer.Audit.requirePaths (row ++ `byte_scale_outcome)
    [row ++ `byte_scale,row ++ `narrow_total,fields ++ `fullStep,fields ++ `fullTrace] []

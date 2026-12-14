import AddressingCounts
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.Addressing
  let reject := `HOLBridge.Physical.ReservedMemory
  let checks := ([`identified,`effective_iff,`disjoint,`at_mode,`all_roots,`comparison,`fetched_comparison,
      `outside_stuck,`outside_comparison,`fields,`complete,`independent,`effective_bit,`census].map (row ++ ·)) ++
    ([`exact_original,`fullFetch,`fullStep,`fullTrace,`comparison].map (reject ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`all_roots,`comparison,`identified,`effective_iff].map (row ++ ·)) ++
      [`HOLBridge.Physical.WritebackPartition.comparison,`HOLBridge.Physical.UnscaledRow.comparison,
       `HOLBridge.Physical.RegisterPartition.comparison,reject ++ `fullStep,`HOLBridge.MemoryReserved.decode_none] ++
      ([`postWstr_structure,`postWldr_structure,`postXstr_structure,`postXldr_structure,
       `preWstr_structure,`preWldr_structure,`preXstr_structure,`preXldr_structure,
       `postBstore_structure,`postBload_structure,`postBsignedX_structure,`postBsignedW_structure,
       `postHstore_structure,`postHload_structure,`postHsignedX_structure,`postHsignedW_structure,
       `preBstore_structure,`preBload_structure,`preBsignedX_structure,`preBsignedW_structure,
       `preHstore_structure,`preHload_structure,`preHsignedX_structure,`preHsignedW_structure,
       `outsideWB_structure,`uBstore_structure,`uBload_structure,`uBsignedX_structure,
       `uBsignedW_structure,`uHstore_structure,`uHload_structure,`uHsignedX_structure,
       `uHsignedW_structure,`uWstore_structure,`uWload_structure,`uXstore_structure,
       `uXload_structure,`outsideUnscaled_structure,`rBstoreUXTWS0_structure,`rBstoreUXTWS1_structure,
       `rBstoreXS0_structure,`rBstoreSXTWS0_structure,`rBstoreSXTWS1_structure,`rBloadUXTWS0_structure,
       `rBloadUXTWS1_structure,`rBloadXS0_structure,`rBloadSXTWS0_structure,`rBloadSXTWS1_structure,
       `rBsignedXUXTWS0_structure,`rBsignedXUXTWS1_structure,`rBsignedXXS0_structure,`rBsignedXXS1_structure,
       `rBsignedXSXTWS0_structure,`rBsignedXSXTWS1_structure,`rBsignedWUXTWS0_structure,`rBsignedWUXTWS1_structure,
       `rBsignedWXS0_structure,`rBsignedWXS1_structure,`rBsignedWSXTWS0_structure,`rBsignedWSXTWS1_structure,
       `rHstoreUXTWS0_structure,`rHstoreUXTWS1_structure,`rHstoreXS0_structure,`rHstoreXS1_structure,
       `rHstoreSXTWS0_structure,`rHstoreSXTWS1_structure,`rHloadUXTWS0_structure,`rHloadUXTWS1_structure,
       `rHloadXS0_structure,`rHloadXS1_structure,`rHloadSXTWS0_structure,`rHloadSXTWS1_structure,
       `rHsignedXUXTWS0_structure,`rHsignedXUXTWS1_structure,`rHsignedXXS0_structure,`rHsignedXXS1_structure,
       `rHsignedXSXTWS0_structure,`rHsignedXSXTWS1_structure,`rHsignedWUXTWS0_structure,`rHsignedWUXTWS1_structure,
       `rHsignedWXS0_structure,`rHsignedWXS1_structure,`rHsignedWSXTWS0_structure,`rHsignedWSXTWS1_structure,
       `xstr0_structure,`xstr3_structure,`xldr0_structure,`xldr3_structure,
       `wstr0_structure,`wstr2_structure,`wldr0_structure,`wldr2_structure,
       `badOption_structure,`xSigned_structure,`wideWIndex_structure,`wideSignedOp_structure,
       `byteXScale_structure,`unusedImm9_structure,`unusedReg_structure].map (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `outside_stuck)
    [`HOLBridge.Physical.WBOutside.exact_original,`HOLBridge.Physical.UnscaledRow.outside_iff,
     `HOLBridge.Physical.RegisterPartition.rejected_original,reject ++ `exact_original] []
  ISAConsumer.Audit.requirePaths (row ++ `outside_comparison) [row ++ `comparison] []
  ISAConsumer.Audit.requirePaths (reject ++ `fullTrace) [`HOLBridge.MemoryReserved.decode_none] []

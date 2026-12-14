import StructureOutsideCounts
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.StructureOutside
  let action := `HOLBridge.StructureMemory
  let checks := ([`covered,`exact_original,`all_roots,`stuck,`comparison,`fetched_comparison,
      `complete,`fields,`fixed,`independent,`outside_iff,`census].map (row ++ ·)) ++
    ([`decode_row,`fetch,`fullStep,`fullTrace,`contiguous,`contiguous_trace,`interleaved_trace].map (action ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`all_roots,`comparison,`stuck,`covered,`exact_original].map (row ++ ·)) ++
      ([`fullStep,`fetch,`decode_row].map (action ++ ·)) ++
      ([`structCtoF_structure,`structOneNine_structure,`structThreeEleven_structure,`structFive_structure,
        `structZero_structure,`structDPair_structure,`structTripleNoPost_structure,`structPairRm0_structure,
        `structPairRm1_structure,`structPairRm2_structure,`structPairRm3_structure,`structPairRm4_structure].map
        (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (action ++ `fullTrace) [action ++ `decode_row] []

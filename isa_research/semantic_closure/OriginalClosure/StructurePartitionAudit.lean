import StructurePartition
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.StructureRow
  let checks := ([`modes,`all_roots,`comparison,`fetched_comparison,`native_history,`full_trace,`census].map (row ++ ·)) ++
    [`HOLBridge.Physical.StructureOutside.census,`HOLBridge.Physical.StructureOne.matched_entries,
     `HOLBridge.Physical.StructureMany.matched_entries,`HOLBridge.Physical.Interleaved.matched_entries]
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`modes,`comparison,`all_roots].map (row ++ ·)) ++
      [`HOLBridge.Physical.StructureOutside.comparison,`HOLBridge.Physical.StructureOne.comparison,
       `HOLBridge.Physical.StructureMany.comparison,`HOLBridge.Physical.Interleaved.comparison,
       `HOLBridge.Physical.StructureGraph.compare,`HOLBridge.StructureMemory.fullStep,`HOLBridge.StructureMemory.decode_row] ++
      ([`structCtoF_structure,`structOneNine_structure,`structThreeEleven_structure,`structFive_structure,
        `structZero_structure,`structDPair_structure,`structTripleNoPost_structure,`structPairRm0_structure,
        `structPairRm1_structure,`structPairRm2_structure,`structPairRm3_structure,`structPairRm4_structure,
        `v1DstoreBase_structure,`v1DstorePost_structure,`v1DloadBase_structure,`v1DloadPost_structure,
        `v1QstoreBase_structure,`v1QstorePost_structure,`v1QloadBase_structure,`v1QloadPost_structure,
        `v2QstoreBase_structure,`v2QstorePost_structure,`v2QloadBase_structure,`v2QloadPost_structure,
        `v3DstoreBase_structure,`v3DstorePost_structure,`v3DloadBase_structure,`v3DloadPost_structure,
        `v3QstoreBase_structure,`v3QstorePost_structure,`v3QloadBase_structure,`v3QloadPost_structure,
        `v4DstoreBase_structure,`v4DstorePost_structure,`v4DloadBase_structure,`v4DloadPost_structure,
        `v4QstoreBase_structure,`v4QstorePost_structure,`v4QloadBase_structure,`v4QloadPost_structure,
        `il2DBase0Store_structure,`il2DBase0Load_structure,`il2DBase1Store_structure,`il2DBase1Load_structure,
        `il2DBase2Store_structure,`il2DBase2Load_structure,`il2DBase3Store_structure,`il2DBase3Load_structure,
        `il2DPost0Store_structure,`il2DPost0Load_structure,`il2DPost1Store_structure,`il2DPost1Load_structure,
        `il2DPost2Store_structure,`il2DPost2Load_structure,`il2DPost3Store_structure,`il2DPost3Load_structure,
        `il2QBase0Store_structure,`il2QBase0Load_structure,`il2QBase1Store_structure,`il2QBase1Load_structure,
        `il2QBase2Store_structure,`il2QBase2Load_structure,`il2QBase3Store_structure,`il2QBase3Load_structure,
        `il2QPost0Store_structure,`il2QPost0Load_structure,`il2QPost1Store_structure,`il2QPost1Load_structure,
        `il2QPost2Store_structure,`il2QPost2Load_structure,`il2QPost3Store_structure,`il2QPost3Load_structure,
        `il3DPost0Store_structure,`il3DPost0Load_structure,`il3DPost1Store_structure,`il3DPost1Load_structure,
        `il3DPost2Store_structure,`il3DPost2Load_structure,`il3DPost3Store_structure,`il3DPost3Load_structure,
        `il3QPost0Store_structure,`il3QPost0Load_structure,`il3QPost1Store_structure,`il3QPost1Load_structure,
        `il3QPost2Store_structure,`il3QPost2Load_structure,`il3QPost3Store_structure,`il3QPost3Load_structure].map
        (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `native_history)
    [`HOLBridge.Physical.StructureOutside.stuck,`HOLBridge.Physical.StructureOne.exact_original,
     `HOLBridge.Physical.StructureMany.exact_original,`HOLBridge.Physical.Interleaved.exact_original] []
  ISAConsumer.Audit.requirePaths (row ++ `full_trace)
    [`HOLBridge.StructureMemory.fullTrace,`HOLBridge.StructureMemory.decode_row] []

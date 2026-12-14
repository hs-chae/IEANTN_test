import InterleavedComparison
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.Interleaved
  let bytes := `HOLBridge.WideByteMap
  let checks := ([`projectedLoad,`projectedStore,`exact_original,`wires,`instruction,`execution,`projected,`total,`trace,`complete,`all_roots,
      `comparison,`fetched_comparison,`observations,`matched_entries,`census].map (row ++ ·)) ++
    ([`read64_eq,`read128_eq,`write64_eq,`write128_eq].map (bytes ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`complete,`all_roots,`comparison,`projected,`exact_original,`wires,`total,`execution,`projectedLoad,`projectedStore].map (row ++ ·)) ++
      [`HOLBridge.Physical.StructureGraph.compare,`HOLBridge.StructureMemory.fullStep,`HOLBridge.StructureMemory.decode_row,
        bytes ++ `write64_eq,bytes ++ `write128_eq] ++
      [`HOLBridge.Physical.Interleaved.reverse2,`HOLBridge.Physical.Interleaved.reverse3,`HOLBridge.Shuffle.load,`HOLBridge.Shuffle.store] ++
      ([`il2DBase0Store_structure,`il2DBase0Load_structure,`il2DBase1Store_structure,`il2DBase1Load_structure,`il2DBase2Store_structure,`il2DBase2Load_structure,`il2DBase3Store_structure,`il2DBase3Load_structure,
        `il2DPost0Store_structure,`il2DPost0Load_structure,`il2DPost1Store_structure,`il2DPost1Load_structure,`il2DPost2Store_structure,`il2DPost2Load_structure,`il2DPost3Store_structure,`il2DPost3Load_structure,
        `il2QBase0Store_structure,`il2QBase0Load_structure,`il2QBase1Store_structure,`il2QBase1Load_structure,`il2QBase2Store_structure,`il2QBase2Load_structure,`il2QBase3Store_structure,`il2QBase3Load_structure,
        `il2QPost0Store_structure,`il2QPost0Load_structure,`il2QPost1Store_structure,`il2QPost1Load_structure,`il2QPost2Store_structure,`il2QPost2Load_structure,`il2QPost3Store_structure,`il2QPost3Load_structure,
        `il3DPost0Store_structure,`il3DPost0Load_structure,`il3DPost1Store_structure,`il3DPost1Load_structure,`il3DPost2Store_structure,`il3DPost2Load_structure,`il3DPost3Store_structure,`il3DPost3Load_structure,
        `il3QPost0Store_structure,`il3QPost0Load_structure,`il3QPost1Store_structure,`il3QPost1Load_structure,`il3QPost2Store_structure,`il3QPost2Load_structure,`il3QPost3Store_structure,`il3QPost3Load_structure].map
        (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `observations)
    [row ++ `exact_original,`HOLBridge.StructureMemory.fullTrace,`HOLBridge.StructureMemory.interleaved_trace] []

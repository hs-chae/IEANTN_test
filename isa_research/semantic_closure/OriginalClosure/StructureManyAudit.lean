import StructureManyComparison
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.StructureMany
  let bytes := `HOLBridge.WideByteMap
  let checks := ([`loaded,`stored,`exact_original,`wires,`instruction,`execution,`projected,`total,`trace,`complete,`all_roots,
      `comparison,`fetched_comparison,`observations,`matched_entries,`census].map (row ++ ·)) ++
    ([`read64_eq,`read128_eq,`write64_eq,`write128_eq].map (bytes ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`complete,`all_roots,`comparison,`projected,`exact_original,`wires,`total,`execution,`loaded,`stored].map (row ++ ·)) ++
      [`HOLBridge.Physical.StructureGraph.compare,`HOLBridge.StructureMemory.fullStep,`HOLBridge.StructureMemory.decode_row,
        bytes ++ `write64_eq,bytes ++ `write128_eq] ++
      ([`v2QstoreBase_structure,`v2QstorePost_structure,`v2QloadBase_structure,`v2QloadPost_structure,
        `v3DstoreBase_structure,`v3DstorePost_structure,`v3DloadBase_structure,`v3DloadPost_structure,
        `v3QstoreBase_structure,`v3QstorePost_structure,`v3QloadBase_structure,`v3QloadPost_structure,
        `v4DstoreBase_structure,`v4DstorePost_structure,`v4DloadBase_structure,`v4DloadPost_structure,
        `v4QstoreBase_structure,`v4QstorePost_structure,`v4QloadBase_structure,`v4QloadPost_structure].map
        (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `observations)
    [row ++ `exact_original,`HOLBridge.StructureMemory.fullTrace,`HOLBridge.StructureMemory.contiguous_trace] []

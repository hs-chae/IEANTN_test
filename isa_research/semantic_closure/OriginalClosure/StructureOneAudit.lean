import StructureOneComparison
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.StructureOne
  let bytes := `HOLBridge.WideByteMap
  let checks := ([`exact_original,`wires,`instruction,`execution,`projected,`total,`trace,`complete,`all_roots,
      `comparison,`fetched_comparison,`observations,`matched_entries,`census].map (row ++ ·)) ++
    ([`read64_eq,`read128_eq,`write64_eq,`write128_eq].map (bytes ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`complete,`all_roots,`comparison,`projected,`exact_original,`wires,`total,`execution].map (row ++ ·)) ++
      [`HOLBridge.Physical.StructureGraph.compare,`HOLBridge.StructureMemory.fullStep,`HOLBridge.StructureMemory.decode_row,
        bytes ++ `write64_eq,bytes ++ `write128_eq] ++
      ([`v1DstoreBase_structure,`v1DstorePost_structure,`v1DloadBase_structure,`v1DloadPost_structure,
        `v1QstoreBase_structure,`v1QstorePost_structure,`v1QloadBase_structure,`v1QloadPost_structure].map
        (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `observations)
    [row ++ `exact_original,`HOLBridge.StructureMemory.fullTrace,`HOLBridge.StructureMemory.contiguous_trace] []

import LCMClosure.WriteHistory
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let root := `LCMClosure.NativeStore.each_write
  let axioms ← collectAxioms root
  unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
    throwError "unapproved axioms for {root}: {axioms}"
  let decl ← getConstInfo root
  logInfo m!"CHECKED {root}: {decl.type}\nAXIOMS {axioms}"
  ISAConsumer.Audit.requirePaths root
    [`LCMClosure.Issued.each,`FreshA64.Application.checked_rows,`LCMClosure.prefix_from_path,
     `LCMClosure.NativeStore.footprint,`HOLBridge.SiteMemory.graph_iff,`HOLBridge.SiteMemory.raw_outcomes,
     `HOLBridge.DeepMind.write64_graph,`HOLBridge.DeepMind.read64_graph,`LCMClosure.NativeStore.edge]
    [`LCMSourcePV.prime_cover_checked,`LCMClosure.NativeStore.historical,`LCMClosure.quantitative]

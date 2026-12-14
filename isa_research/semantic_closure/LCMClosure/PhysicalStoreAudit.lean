import LCMClosure.PhysicalStoreConsumer
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let n := `LCMClosure.PhysicalStoreSite
  for root in [`image_site,`original,`original_unique,`outcomes,`sharp,`full_original,`observations,
      `from_native,`from_linux,`from_independent,`issued,`cover,`historical].map (n ++ ·) do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (n ++ `full_original)
    [n ++ `original,n ++ `sharp,n ++ `outcomes,`HOLBridge.Physical.MemSite.exact_original,
     `HOLBridge.Physical.siteStr_structure,`HOLBridge.Physical.MemSite.deterministic,`HOLBridge.SiteMemory.step,
     `LCMClosure.Store.checked_step,`LCMClosure.Store.common_successors] []
  ISAConsumer.Audit.requirePaths (n ++ `historical)
    [n ++ `cover,n ++ `issued,n ++ `original_unique,`HOLBridge.Physical.MemSite.exact_original,
     `HOLBridge.Physical.MemSite.deterministic,`LCMClosure.NativeStore.each_write,
     `HOLBridge.DeepMind.read64_graph,`BinaryLCM.quantitative_of_finite]
    [`LCMClosure.NativeStore.quantitative_from_stores,`LCMSourcePV.prime_cover_checked]

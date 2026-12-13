import LCMClosure.StoreLog
import LCMClosure.ThreeStores
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`LCMClosure.ThreeStores.common,`LCMClosure.StoreLog.native,`LCMClosure.StoreLog.carry_fields,
    `LCMClosure.StoreLog.complete,`LCMClosure.StoreLog.history_and_cover]
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths `LCMClosure.StoreLog.history_and_cover
    [`LCMClosure.StoreLog.native,`LCMClosure.StoreLog.carry_fields,`LCMClosure.StoreLog.Returns.forget,
     `LCMClosure.StoreLog.complete,`LCMClosure.NativeStore.stored_cover,`LCMClosure.NativeStore.each_write,
     `HOLBridge.SiteMemory.graph_iff,`HOLBridge.SiteMemory.raw_outcomes,`BinaryLCM.valid_trace]
    [`LCMSourcePV.prime_cover_checked,`LCMClosure.NativeStore.historical,`LCMClosure.quantitative]
  ISAConsumer.Audit.requirePaths `LCMClosure.ThreeStores.common
    [`HOLBridge.RegisterOffset.outcomes,`HOLBridge.RegisterOffset.native_total,`LCMClosure.Store.common_successors,
     `HOLBridge.RegisterOffset.fullStep,`LCMClosure.Store.checked_step,`LCMClosure.Store.original_step] []

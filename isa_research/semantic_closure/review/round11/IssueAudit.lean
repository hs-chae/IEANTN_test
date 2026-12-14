import EveryPrefix
import ReturnControl
import ISAConsumer.Audit
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let root := `RoundEleven.issued_without_final_change
  let yes := [`RoundEleven.write_twice, `RoundEight.SourceReturn.complete_memory,
    `RoundSeven.visible_receipt, `LCMClosure.PhysicalStoreSite.issued,
    `LCMClosure.StoreLog.complete]
  let no := [`RoundEight.SourceReturn.shortcut]
  ISAConsumer.Audit.requirePaths root yes no
  let axs ← collectAxioms root
  unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected {axs}"
  logInfo m!"AXIOMS {root} {axs}"

run_cmd liftTermElabM do
  let root := `RoundEleven.every_issued_store_preserves_memory
  ISAConsumer.Audit.requirePaths root
    [`RoundEleven.every_prefix, `RoundEleven.issued_without_final_change, `BinaryLCM.model_step,
     `LCMClosure.reference_edge, `LCMClosure.NativeStore.edge, `BinaryLCM.output_readback]
    [`RoundEight.SourceReturn.shortcut]
  let axs ← collectAxioms root
  unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected {axs}"
  logInfo m!"AXIOMS {root} {axs}"

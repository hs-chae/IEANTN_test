import PhysicalWrites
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

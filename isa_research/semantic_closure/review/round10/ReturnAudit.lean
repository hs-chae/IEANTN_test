import ReturnControl
import EveryByte
import WeightedHistorical
import ISAConsumer.Audit
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let check (root : Name) (yes no : List Name) : MetaM Unit := do
    let env ← getEnv
    for name in no do
      unless env.contains name do throwError "unloaded exclusion {name}"
    ISAConsumer.Audit.requirePaths root yes no
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms at {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  let actual := [`RoundSeven.sparse_prime, `RoundSeven.scan_sound,
    `LCMClosure.TrialArithmetic.same_trace, `AslClosure.Ports.Pages.first_returns,
    `AslClosure.tick_eq, `RoundEight.SourceReturn.admitted,
    `FreshA64.Application.machine_returns]
  let optimized := [`RoundEight.WeightedCover.weighted_lower, `RoundEight.WeightedCover.monotone_cost_optimum]
  check `RoundEight.SourceReturn.historical
    ([`RoundEight.SourceReturn.matched_cover, `BinaryLCM.quantitative_of_finite] ++ actual)
    (optimized ++ [`RoundEight.WeightedCover.historical, `RoundEight.MinimumCover.original_and_optimum,
                 `RoundEight.SourceReturn.shortcut])
  check `RoundEight.SourceReturn.source_original_buffer
    (actual ++ optimized ++ [`RoundEight.MinimumCover.original_and_optimum]) [`RoundEight.SourceReturn.shortcut]
  check `RoundEight.SourceReturn.return_contract_collision [`LCMClosure.reference_edge,
    `RoundEight.SourceReturn.shortcut, `AslClosure.Ports.Pages.first_returns] optimized
  check `RoundEight.SourceReturn.complete_memory
    [`LCMClosure.reference_buffer, `FreshTransfer.original_frame, `FreshTransfer.original_machine_returns,
      `AslClosure.tick_eq, `RoundEight.SourceReturn.admitted]
    (optimized ++ [`RoundEight.SourceReturn.shortcut, `RoundSeven.sparse_prime])
  check `RoundEight.SourceReturn.page_commutes
    [`RoundEight.SourceReturn.complete_memory, `AslClosure.Ports.Pages.first_returns, `AslClosure.Ports.Pages.stores_through]
    (optimized ++ [`RoundEight.SourceReturn.shortcut, `RoundSeven.sparse_prime])

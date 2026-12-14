import MinimumCover
import WeightedHistorical
import MonotoneCosts
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let audit (root : Name) (required excluded : List Name) : MetaM Unit := do
    let env ← getEnv
    for name in excluded do
      unless env.contains name do throwError "unloaded exclusion {name}"
    ISAConsumer.Audit.requirePaths root required excluded
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  let dual := [`RoundEight.WeightedCover.select_witnesses, `RoundEight.MinimumCover.composite_sound]
  let machine := [`RoundSeven.sparse_cover, `RoundSeven.sparse_prime, `RoundSeven.scan_sound,
    `LCMClosure.TrialArithmetic.same_trace]
  audit `RoundEight.WeightedCover.weighted_lower
    (dual ++ [`RoundSeven.required_iff]) (machine ++ [`BinaryLCM.primeTest_sound, `RoundEight.WeightedCover.covers])
  audit `RoundEight.MinimumCover.returned_minimizes
    (dual ++ machine ++ [`RoundEight.WeightedCover.cardinal_lower]) [`RoundEight.WeightedCover.weighted_optimum]
  audit `RoundEight.WeightedCover.weighted_optimum
    (dual ++ [`RoundEight.WeightedCover.weighted_lower, `RoundEight.WeightedCover.covers,
      `RoundSix.selectGap, `BinaryLCM.primeTest_sound]) machine
  audit `RoundEight.WeightedCover.monotone_cost_optimum dual
    (machine ++ [`RoundEight.WeightedCover.weighted_lower, `RoundEight.WeightedCover.weighted_optimum])
  audit `RoundEight.WeightedCover.historical
    [`RoundEight.WeightedCover.covers, `RoundSix.selectGap, `BinaryLCM.quantitative_of_finite]
    (machine ++ [`RoundEight.WeightedCover.weighted_lower, `RoundEight.WeightedCover.weighted_optimum])

import PrefilledTrials
import DivisionQuadrants
import ISAConsumer.Audit
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let check (root : Name) (yes no : List Name) : MetaM Unit := do
    for target in yes ++ no do
      unless (← getEnv).contains target do throwError "unloaded {target}"
    ISAConsumer.Audit.requirePaths root yes no
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  check `RoundTwelve.distinct_missing_sites
    [`RoundSeven.receipt_distinct, `RoundSeven.receipt_length, `LCMClosure.PhysicalDivision.each_trial,
     `LCMClosure.PhysicalDivision.at_trial, `LCMClosure.UnsignedDivision.produced,
     `LCMClosure.PhysicalDivision.exact_original, `LCMClosure.TrialArithmetic.same_trace]
    [`RoundTwelve.largest_allowed, `LCMClosure.PhysicalDivision.three, `LCMClosure.CheckedDivision.both_iff]
  check `RoundTwelve.source_is_nonidentifying
    [`RoundTwelve.allowed_relations, `RoundTwelve.largest_allowed, `RoundTwelve.unconstrained_off_image,
     `LCMClosure.PhysicalDivision.exact_original] [`LCMClosure.TrialArithmetic.same_trace]
  check `LCMClosure.PhysicalDivision.three [`LCMClosure.PhysicalDivision.exact_original, `LCMClosure.CheckedDivision.full]
    [`LCMClosure.PhysicalDivision.at_trial]
  check `LCMClosure.CheckedDivision.both_iff [`LCMClosure.CheckedDivision.full] [`LCMClosure.PhysicalDivision.three]
  check `RoundTwelve.full_trial_sites
    [`LCMClosure.PhysicalDivision.each_trial, `LCMClosure.PhysicalDivision.at_trial,
     `LCMClosure.UnsignedDivision.produced, `LCMClosure.PhysicalDivision.exact_original]
    [`RoundSeven.receipt_length, `RoundSeven.receipt_distinct, `RoundSeven.sparse_prime]
  check `RoundTwelve.prefilled_trials
    [`RoundTwelve.full_trial_sites, `RoundEleven.every_issued_store_preserves_memory,
     `LCMClosure.PhysicalStoreSite.issued, `RoundSeven.visible_receipt]
    [`RoundTwelve.largest_allowed]
  check `RoundTwelve.all_quadrants
    [`LCMClosure.PhysicalDivision.three, `LCMClosure.CheckedDivision.both_iff,
     `LCMClosure.PhysicalDivision.exact_original]
    [`RoundTwelve.full_trial_sites, `RoundTwelve.source_is_nonidentifying]

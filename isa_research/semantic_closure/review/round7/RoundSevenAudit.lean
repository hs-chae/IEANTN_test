import Visible
import WrongImage
import ISAConsumer.Audit

open Lean Meta Elab Command

/- Inspect elaborated declaration values recursively, across namespace boundaries. All the
    excluded constants must be loaded too, so a misspelled exclusion cannot pass. -/
run_cmd liftTermElabM do
  let review (root : Name) (required excluded : List Name) : MetaM Unit := do
    let env ← getEnv
    for name in excluded do
      unless env.contains name do throwError "unloaded exclusion {name}"
    ISAConsumer.Audit.requirePaths root required excluded
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  let legacy := [`ISAConsumer.returned_cover, `ISAConsumer.expected_checked,
    `BinaryLCM.primeTest_sound, `BinaryLCM.covered_of_returned,
    `LCMClosure.TrialArithmetic.BranchCertificate.prime, `LCMClosure.TrialArithmetic.retired_nonfactor,
    `LCMClosure.TrialArithmetic.cover, `LCMClosure.TrialArithmetic.historical,
    `RoundSix.from_trials]
  let completion := [`LCMClosure.TrialArithmetic.same_trace, `RoundSix.trial_events,
    `RoundSix.checked_trial, `RoundSeven.authenticated_first, `RoundSix.canonical,
    `FreshA64.Application.machine_returns]
  let semantics := [`RoundSeven.local_word, `RoundSeven.physical_pc, `RoundSeven.site_tags,
    `LCMClosure.TrialArithmetic.physical_remainder, `LCMClosure.TrialArithmetic.slice,
    `HOLBridge.Physical.deterministic]
  review `RoundSeven.scan_sound semantics (legacy ++ completion)
  review `RoundSeven.sparse_prime
    ([`RoundSeven.scan_sound, `RoundSeven.mem_index, `RoundSeven.required_iff,
      `Nat.exists_prime_and_dvd] ++ semantics)
    (legacy ++ completion ++ [`RoundSeven.actual, `RoundSeven.receipt_observed])
  review `RoundSeven.historical
    ([`RoundSeven.sparse_cover, `RoundSeven.sparse_prime, `RoundSeven.scan_sound,
      `RoundSeven.seen, `RoundSeven.actual, `RoundSix.selectGap,
      `BinaryLCM.quantitative_of_finite] ++ semantics ++ completion)
    legacy
  review `RoundSeven.visible_receipt
    ([`RoundSeven.receipt_observed, `RoundSeven.receipt_length, `RoundSeven.receipt_distinct,
      `RoundSeven.seen, `RoundSeven.ct_original, `RoundSeven.local_word] ++ completion)
    (legacy ++ [`RoundSeven.sparse_prime, `RoundSeven.scan_sound, `RoundSeven.historical])
  review `RoundSeven.Control.spoof [`RoundSeven.Control.real_run, `RoundSeven.Control.run,
    `RoundSeven.scan, `Arm64.stepEffects] (legacy ++ completion)

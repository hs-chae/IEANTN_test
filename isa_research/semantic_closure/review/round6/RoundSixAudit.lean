import TrialChecker
import Distinct
import ExtraStep
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let proof := `RoundSix.historical
  let count := `RoundSix.reached_count
  for root in [proof,count,`RoundSix.Checker.checked_cover,`RoundSix.Control.extra_return_step,`RoundSix.from_trials,`RoundSix.canonical,`RoundSix.accepted_prime] do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected assumption in {root}: {axioms}"
  ISAConsumer.Audit.requirePaths proof
    [`RoundSix.TrialEvidence.prime,`RoundSix.tested_nonfactor,`RoundSix.trial_site,
     `RoundSix.original_trial,`RoundSix.trial_events,`RoundSix.canonical,`RoundSix.selectGap,
     `LCMClosure.DivisionTrace.Before.split,`HOLBridge.Division.fullTrace,
     `FreshTransfer.original_machine_returns,`BinaryLCM.quantitative_of_finite]
    [`ISAConsumer.returned_cover,`ISAConsumer.expected_checked,`BinaryLCM.primeTest_sound,
     `BinaryLCM.covered_of_returned,`LCMClosure.DivisionTrace.historical_from_trace,
     `LCMClosure.DivisionTrace.cover,`LCMSourcePV.prime_cover_checked]
  ISAConsumer.Audit.requirePaths `RoundSix.Checker.checked_cover
    [`RoundSix.Checker.accepts_iff,`RoundSix.TrialEvidence.prime,`RoundSix.trial_events] []
  ISAConsumer.Audit.requirePaths count [`RoundSix.observation_injective,`RoundSix.trial_count,
    `RoundSix.original_trial,`RoundSix.trial_events,`HOLBridge.Division.fullTrace] []

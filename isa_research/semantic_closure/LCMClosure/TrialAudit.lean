import LCMClosure.TrialCover
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let localName := `LCMClosure.TrialArithmetic
  for root in [`source_quotient,`remainder,`branch_taken,`branch_target,`slice,`physical_remainder,`nonzero_at_fallthrough,`retired_nonfactor,
      `same_trace,`BranchCertificate.prime,`cover,`historical] do
    let name := localName ++ root
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (localName ++ `historical)
    [localName ++ `cover,localName ++ `BranchCertificate.prime,localName ++ `retired_nonfactor,
     localName ++ `physical_remainder,localName ++ `nonzero_at_fallthrough,`HOLBridge.Physical.deterministic,
     localName ++ `branch_target,localName ++ `remainder,localName ++ `source_quotient,
     localName ++ `same_trace,localName ++ `slice,`RoundSix.trial_events,`RoundSix.canonical,
     `LCMClosure.LegacyRounding.guarded,`LCMClosure.LegacyRounding.down_source,`LCMClosure.LegacyRounding.up_source,
     `HOLBridge.Multiply.PrimeCover.source_step,`HOLBridge.Multiply.PrimeCover.trial_remainder,
     `HOLBridge.TestBranch.fullStep,`HOLBridge.TestBranch.graph_iff,`HOLBridge.Division.fullStep,
     `RoundSix.selectGap,`BinaryLCM.quantitative_of_finite]
    [`RoundSix.from_trials,`RoundSix.TrialEvidence.prime,`RoundSix.historical,`ISAConsumer.returned_cover,
     `ISAConsumer.expected_checked,`BinaryLCM.primeTest_sound,`BinaryLCM.covered_of_returned,
     `LCMClosure.DivisionTrace.historical_from_trace,`LCMClosure.DivisionTrace.cover,
     `LCMSourcePV.prime_cover_checked]

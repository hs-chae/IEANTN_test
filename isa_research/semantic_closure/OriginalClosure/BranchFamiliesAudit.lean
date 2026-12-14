import OriginalClosure.BranchFamilies
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for root in [`OriginalClosure.BranchFamilies.exact_words,`OriginalClosure.BranchFamilies.compare_split,
      `OriginalClosure.BranchFamilies.whole] do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom at {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths `OriginalClosure.BranchFamilies.whole
    [`OriginalClosure.BranchFamilies.exact_words,`HOLBridge.DirectBranch.all_outcomes_iff,
     `HOLBridge.TestBranch.all_outcomes_iff,`HOLBridge.Conditional.all_outcomes_iff,`HOLBridge.Select.all_outcomes_iff,
     `HOLBridge.DirectBranch.raw_complete,`HOLBridge.TestBranch.flags_complete,
     `HOLBridge.TestBranch.bit_complete,`HOLBridge.TestBranch.compare_complete,
     `HOLBridge.Conditional.raw_complete,`HOLBridge.Select.raw_complete] []

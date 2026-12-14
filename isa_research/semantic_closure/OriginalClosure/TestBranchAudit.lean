import TestBranchSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.TestBranch
  for n in [`flags_complete,`compare_complete,`bit_complete,`flags_fields,`compare_fields,`bit_fields,
            `raw_decode,`raw_counts,`numeric,`offset14,`offset19,`execution,`graph_iff,`fullStep,`fullTrace,
            `all_outcomes_iff,`unchanged_iff,`events] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

import BranchSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.DirectBranch
  for n in [`raw_complete,`raw_fields,`graph_iff,`fullStep,`fullTrace,`outcomes,`events,
            `representatives,`unchanged_iff,`all_outcomes_iff] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

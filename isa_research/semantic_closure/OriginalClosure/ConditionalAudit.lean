import CondSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.Conditional
  for n in [`raw_complete,`raw_fields,`raw_decode,`raw_cell,`raw_count,`numeric,`test_iff,`source_flags,`overflow,`execution,
            `graph_iff,`fullStep,`fullTrace,`all_outcomes_iff,`events] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

import ShiftSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.VariableShift
  for n in [`raw_complete, `raw_fields, `raw_decode, `word_numeric, `raw_count, `shift_digits, `bitGraph_iff, `graph_iff, `all_outcomes_iff, `fullStep, `fullTrace, `events] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

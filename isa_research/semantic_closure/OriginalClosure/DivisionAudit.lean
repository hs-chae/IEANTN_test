import Division
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.Division
  for n in [`raw_complete, `raw_fields, `outside_fields, `raw_counts, `decode_outside, `execution, `unsigned64_nat, `fullStep, `fullTrace, `empty_agreement_iff, `unique_running, `representatives] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

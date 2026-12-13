import RowSimulation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let forms := `HOLBridge.FamilyMemory
  let step := `HOLBridge.RegisterOffset
  let roots := ([`row_complete,`row_fields,`row_count,`row_decode].map (forms ++ ·)) ++
    ([`normal_iff,`outcomes,`matched_entries,`fullStep,`fullTrace,`events,
      `excluded_mismatch,`rejectedSP,`native_total].map (step ++ ·))
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

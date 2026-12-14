import MultiplyFormulaTransfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `HOLBridge.Multiply
  for n in [`acc_complete,`long_complete,`unsigned_high_complete,`signed_high_complete,`raw_fields,
            `raw_counts,`raw_decode,`numeric,`primecover_words,`integerGraph_iff,`high_unsigned,`high_signed,
            `unsigned_low,`unsigned_sub,`execution,`graph_iff,`fullStep,`fullTrace,`all_outcomes_iff,`events] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

run_cmd liftTermElabM do
  for n in [`HOLBridge.Physical.MulFamily.exact_original,`HOLBridge.Physical.MulFamily.original_comparison_iff,
      `HOLBridge.Physical.MulFamily.guard_iff,`HOLBridge.Physical.MulFamily.outcome_iff,
      `HOLBridge.Physical.MulFamily.observations] do
    let axs ← collectAxioms n
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {n}: {axs}"
    let info ← getConstInfo n
    logInfo m!"CHECKED {n}: {info.type}\nAXIOMS {axs}"

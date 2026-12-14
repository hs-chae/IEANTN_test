import GuardReadback
import OriginalClosure.ValueAudit

open Lean Elab Command
run_cmd liftTermElabM do
  let name := `RoundFourteen.exact_return
  OriginalClosure.ValueAudit.requirePaths name
    [`RoundFourteen.first_schedule,`RoundFourteen.original_walk,`RoundFourteen.measured_return,
     `RoundFourteen.measured_rows,`RoundFourteen.measured_store,`RoundFourteen.measured_desc,
     `RoundFourteen.measured_trial,`RoundFourteen.ins15,`RoundFourteen.ins21,`RoundFourteen.ins25,
     `RoundFourteen.ins34,`RoundFourteen.ins40,`FreshTransfer.checked_edge,`FreshTransfer.agree_at,
     `FreshA64.Application.checked_rows,`RoundSeven.site_tags,`RoundSeven.visible_receipt,
     `RoundFourteen.tally_rows,`RoundFourteen.saved_rows,`RoundFourteen.checked_census,
     `FreshTransfer.readback_eq,`RoundSix.canonical]
    [`RoundFourteen.ins32]
  let axioms ← Lean.collectAxioms name
  unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
    throwError "unexpected axiom {axioms}"
  logInfo m!"AXIOMS {axioms}"

run_cmd liftTermElabM do
  let root := `RoundFourteen.encoded_first
  OriginalClosure.ValueAudit.requirePaths root
    [`RoundFourteen.exact_return,`RoundFourteen.lossless,`RoundFourteen.rows_codec,
     `RoundFourteen.restore,`RoundFourteen.pack,`RoundFourteen.original_walk,`RoundSeven.site_tags] []
  let axioms ← Lean.collectAxioms root
  unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
    throwError "unexpected axiom {axioms}"
  logInfo m!"AXIOMS {axioms}"

run_cmd liftTermElabM do
  let root := `RoundFourteen.historical
  OriginalClosure.ValueAudit.requirePaths root
    [`RoundFourteen.exact_return,`RoundFourteen.guard_cover,`RoundFourteen.transmitted_readback,
     `RoundFourteen.guardWords,`FreshTransfer.readback_eq,`FreshTransfer.output_math,
     `BinaryLCM.quantitative_of_finite,`RoundFourteen.original_walk,`RoundSeven.site_tags]
    [`RoundSeven.historical]
  let axioms ← Lean.collectAxioms root
  unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
    throwError "unexpected axiom {axioms}"
  logInfo m!"AXIOMS {axioms}"

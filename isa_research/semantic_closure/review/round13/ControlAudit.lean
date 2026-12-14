import Admission
import RawInventory
import ReturnedControl
import OriginalClosure.ValueAudit
open Lean Meta Elab Command
run_cmd liftTermElabM do
  if (← getEnv).header.moduleNames.contains `IEANTN.Nodes.Lcm.v2.Conclusions then
    throwError "unrelated LCM conclusions were imported by the FP review"
  let check (root : Name) (yes no : List Name) : MetaM Unit := do
    for n in yes++no do unless (←getEnv).contains n do throwError "unloaded {n}"
    OriginalClosure.ValueAudit.requirePaths root yes no
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected {axs}"
    logInfo m!"AXIOMS {root} {axs}"
  check `RoundThirteen.decoder_iff_table
    [`RoundThirteen.decode_iff_accepts,`RoundThirteen.raw_iff_table,`OriginalClosure.FPControl.reg_decode,
     `OriginalClosure.FPControl.zero_decode,`OriginalClosure.FPControl.select_decode,
     `OriginalClosure.FPControl.diagram_checked,`FreshFP.Strict.checkedDecode]
    [`OriginalClosure.FPControl.strict_image,`RoundThirteen.scheduled_return]
  check `RoundThirteen.other_decoders_absent
    [`RoundThirteen.other_raw_sites,`RoundThirteen.physical_word,`OriginalClosure.Scalar.wordAt,`RoundThirteen.decode_iff_accepts]
    [`OriginalClosure.FPControl.strict_image,`RoundThirteen.scheduled_return]
  check `RoundThirteen.admission_boundary
    [`OriginalClosure.FPControl.nuStep,`OriginalClosure.FPControl.signaling,
     `OriginalClosure.FPControl.reg_run,`SemanticFP.Nu.nuStep]
    [`SemanticFP.Nu.firstReturn,`OriginalClosure.FPControl.strict_bound]

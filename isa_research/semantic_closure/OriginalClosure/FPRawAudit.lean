import OriginalClosure.FPControlAgreement
import SharpThreshold
import Admission

namespace OriginalClosure.FPControl.Raw
open FreshFP SemanticFP

theorem scheduled_enclosure (choices : Nat → Strict.State → Bool) (start : Nat) :
    ∃ t, Scalar.follow step choices start 12245 Strict.nuStart=some t ∧
      (Arm.unpack64 t.v[0]!).map Arm.Value.real=some RoundThirteen.center ∧ t.fpsr=16 ∧
      |FKS2Numerics.v1.nuAsympE30-(RoundThirteen.center : ℝ)|≤(1:ℝ)/10^15 ∧
      (633809321:ℝ)/10^15 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30 < (633809324:ℝ)/10^15 := by
  rw [steps]
  obtain ⟨t,path,word,status,range,lo,hi⟩ := RoundThirteen.scheduled_enclosure choices start
  exact ⟨t,path,word,status,abs_le.mpr (by constructor <;> linarith [range.1,range.2]),lo,hi⟩

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let names := [`RoundThirteen.decoder_iff_table,`RoundThirteen.strict_raw_sites,`RoundThirteen.other_decoders_absent,
    `RoundThirteen.mislabeled_control,`RoundThirteen.admission_boundary,`RoundThirteen.enclosure_width,
    `OriginalClosure.FPControl.Raw.compare_states,`OriginalClosure.FPControl.Raw.select_states,
    `OriginalClosure.FPControl.Raw.same,`OriginalClosure.FPControl.Raw.application,
    `OriginalClosure.FPControl.Raw.scheduled_enclosure]
  for name in names do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.FPControl.Raw.application
    [`RoundThirteen.raw_iff_table,`OriginalClosure.FPControl.Raw.read_result,`OriginalClosure.FPControl.recover,
     `OriginalClosure.FPControl.cmp_checked,`OriginalClosure.FPControl.sel_checked,`SemanticFP.Nu.return_error,
     `SemanticFP.Nu.returned_thresholds,`SemanticFP.Nu.readback,`OriginalClosure.Scalar.wordAt]
    [`OriginalClosure.FPControl.strict_bound,`SemanticFP.Nu.actual_thresholds]
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.FPControl.Raw.scheduled_enclosure
    [`RoundThirteen.raw_iff_table,`RoundThirteen.scheduled_enclosure,`OriginalClosure.FPControl.recover,
     `SemanticFP.Nu.readback,`SemanticFP.Nu.return_error,`CompilerValidation.FPSource.Certified.forward_error] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.FPControl.Raw.compare_states
    [`SemanticFP.compare_eq_reference,`OriginalClosure.FPControl.reg_run,`OriginalClosure.FPControl.signaling] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.FPControl.Raw.select_states
    [`OriginalClosure.FPControl.select_run,`OriginalClosure.FPControl.all_conditions,`AslClosure.Legacy.Condition.sourced_equal] []

end OriginalClosure.FPControl.Raw

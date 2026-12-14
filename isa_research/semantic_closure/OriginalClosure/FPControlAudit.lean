import OriginalClosure.FPControlApplication
import OriginalClosure.FPControlExamples
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let space := `OriginalClosure.FPControl
  for n in [`diagram_checked,`operation_checked,`reg_image,`zero_image,`select_image,
      `reg_decode,`zero_decode,`select_decode,`all_conditions,`signaling,`fixed_restrict,
      `access_first,`reg_run,`zero_run,`chosen_low,`denorm_first,`invalid_after_idc,`both_sticky,
      `strict_image,`own_refines,`valid_step,`recover,`readback,`strict_bound] do
    let name := space ++ n
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths (space ++ `strict_bound)
    ([`readback,`recover,`transfer,`valid_step,`strict_image,`reg_image,`select_image,
      `reg_decode,`select_decode,`signaling,`operation_checked,`diagram_checked,`condition,
      `compareEffect,`applyEvent,`event,`all_conditions].map (space ++ ·) ++
    [`SemanticFP.Nu.returned_thresholds,`SemanticFP.Nu.return_error,`SemanticFP.Nu.readback,
     `OriginalClosure.Scalar.wordAt,`OriginalClosure.Scalar.trap_classification,`OriginalClosure.Scalar.vector_source,
     `OriginalClosure.Scalar.source_parse,`AslClosure.Legacy.Condition.sourced_equal,
     `SemanticFP.CompareSource.source_parses,`SemanticFP.RegisterSource.a64_eq,`SemanticFP.UnpackSource.program_eq])
    [`SemanticFP.Nu.actual_thresholds,`OriginalClosure.Scalar.nu_bound_from_execution]
  OriginalClosure.ValueAudit.requirePaths (space ++ `own_refines)
    [`SemanticFP.Nu.step_correct,`SemanticFP.compare_eq_reference,space ++ `valid_step] []

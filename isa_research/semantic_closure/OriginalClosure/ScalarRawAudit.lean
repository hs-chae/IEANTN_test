import OriginalClosure.ScalarRawClosure
import OriginalClosure.ValueAudit

namespace OriginalClosure.Scalar.Raw
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.Scalar.Raw.which_iff,`OriginalClosure.Scalar.Raw.decoded_fields,
    `OriginalClosure.Scalar.Raw.precision_masks,`OriginalClosure.Scalar.Raw.actual_counts,
    `OriginalClosure.Scalar.Raw.admitted_precision,`OriginalClosure.Scalar.Raw.erased_tag,
    `OriginalClosure.Scalar.Raw.nu_states,`OriginalClosure.Scalar.Raw.fft_states,
    `OriginalClosure.Scalar.Raw.nu_closure,`OriginalClosure.Scalar.Raw.vector_closure,
    `OriginalClosure.Scalar.Raw.strict_return,`OriginalClosure.Scalar.Raw.polynomial,
    `OriginalClosure.Scalar.Raw.scheduled_write,`OriginalClosure.Scalar.Raw.vector_polynomial]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Scalar.Raw.strict_return
    [`OriginalClosure.Scalar.Raw.nu_eq,`OriginalClosure.Scalar.Raw.at_pc,`OriginalClosure.Scalar.Raw.nu_table,
     `OriginalClosure.FPControl.Raw.scheduled_enclosure,`OriginalClosure.FPControl.recover,
     `OriginalClosure.Scalar.nu_step_eq,`OriginalClosure.Scalar.observed_eq,`OriginalClosure.Scalar.source_parse,
     `SemanticFP.Nu.return_error,`CompilerValidation.FPSource.Certified.forward_error]
    [`SemanticFP.Nu.actual_thresholds]
  for root in [`OriginalClosure.Scalar.Raw.scheduled_write,`OriginalClosure.Scalar.Raw.vector_polynomial] do
    OriginalClosure.ValueAudit.requirePaths root
      [`OriginalClosure.Scalar.Raw.fft_eq,`OriginalClosure.Scalar.Raw.at_pc,`OriginalClosure.Scalar.fft_step_eq,
       `OriginalClosure.Scalar.observed_eq,`OriginalClosure.Scalar.source_parse,
       `SemanticFP.FFTError.enclosures,`SemanticFP.FFTError.polynomial] [`SemanticFP.FFTError.scalarPolynomial,`SemanticFP.FFTError.vectorPolynomial]
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Scalar.Raw.admitted_precision
    [`OriginalClosure.Scalar.Raw.all_double,`RoundThirteen.physical_word,`OriginalClosure.Scalar.Raw.which_iff,
     `OriginalClosure.Scalar.source_parse] []
end OriginalClosure.Scalar.Raw

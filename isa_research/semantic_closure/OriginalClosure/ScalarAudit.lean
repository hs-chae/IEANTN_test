import OriginalClosure.ScalarApplications
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `OriginalClosure.Scalar
  for n in [`source_parse,`physical_image,`strict_decode,`fft_decode,`trap_classification,`choices_eq_iff,
      `success_iff,`write_frame,`nu_bound,`fft_bound,`scalar_bound,`harness_bound,`every_schedule_returns,
      `nu_bound_from_execution,`polynomial_from_execution,`native_polynomial] do
    let name := ns ++ n
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  for (root,reach,exclude) in [
    (`nu_bound_from_execution,[`nu_bound,`nu_step_eq,`nu_first],[`SemanticFP.Nu.actual_thresholds]),
    (`polynomial_from_execution,[`process_step_eq,`scalar_bound,`harness_bound],[`SemanticFP.FFTError.scalarPolynomial]),
    (`native_polynomial,[`native_agrees,`fft_bound,`fft_step_eq],[`SemanticFP.FFTError.vectorPolynomial])] do
    OriginalClosure.ValueAudit.requirePaths (ns ++ root)
      ((reach ++ [`perform_checked,`observed_eq,`low128,`trap_classification,`source_parse,`vector_source,
        `encoding,`sizeAndMode,`operation,`readTrap,`readAccess,`wordAt]).map (ns ++ ·)) exclude
  OriginalClosure.ValueAudit.requirePaths (ns ++ `native_polynomial)
    [`OriginalClosure.FFTNativeSuffix.original,`OriginalClosure.FFTNativeSuffix.returned,
     `SemanticFP.FFTError.polynomial] []

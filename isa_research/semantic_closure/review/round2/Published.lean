import LCMClosure.RawStep
import LCMClosure.Endpoint
import ISAConsumer.Audit
import SemanticFP.NuError
import SemanticFP.FFTError

open Lean Elab Command
run_cmd liftTermElabM do
  let checks := [
    (`LCMClosure.quantitative,
     [`LCMClosure.Store.primecover_store,`LCMClosure.Store.raw_project_iff,
      `LCMClosure.Store.native_decode,`LCMClosure.Store.independent_decode,
      `LCMClosure.follow,`LCMClosure.reference_buffer,`BinaryLCM.Reference.readback,
      `BinaryLCM.covered_of_returned,`BinaryLCM.quantitative_of_finite],
     [`LCMClosure.Store.common_successors,`LCMClosure.Store.checked_step,`BinaryLCM.realized_cover]),
    (`SemanticFP.Nu.actual_thresholds,
     [`SemanticFP.Nu.firstReturn,`SemanticFP.Nu.readback,`SemanticFP.Nu.return_error,
      `SemanticFPInput.raw_parses,`CompilerValidation.FPSource.Certified.forward_error],
     [`FKS2Scalar.forward_error,`FKS2Scalar.original_threshold_discrepancy]),
    (`SemanticFP.FFTError.scalarPolynomial,
     [`SemanticFPInput.raw_parses,`SemanticFP.Process.firstWrite,
      `SemanticFP.FFTError.enclosures,`FFTWPoly.ExactEndpoint.all17_enclosed],
     [`FFTWPoly.ExactEndpoint.mathematical_endpoint])]
  for (root, needed, absent) in checks do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom at {root}: {axioms}"
    logInfo m!"ROOT {root}; AXIOMS {axioms}"
    ISAConsumer.Audit.requirePaths root needed absent

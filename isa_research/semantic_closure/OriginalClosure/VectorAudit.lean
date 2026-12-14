import OriginalClosure.VectorAgreement
import OriginalClosure.VectorInventory
import OriginalClosure.VectorExamples
import OriginalClosure.ValueAudit

namespace OriginalClosure.Vector
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let names := [`OriginalClosure.Vector.half_masks,`OriginalClosure.Vector.covers_precisions,
    `OriginalClosure.Vector.physical_site,`OriginalClosure.Vector.vector_sites,`OriginalClosure.Vector.absent_elsewhere,
    `OriginalClosure.Vector.each_lane_inexact,`OriginalClosure.Vector.two_lane_states,`OriginalClosure.Vector.workload_closure,
    `OriginalClosure.Vector.diagram_parsed,`OriginalClosure.Vector.formats,
    `OriginalClosure.Vector.physical_image,`OriginalClosure.Vector.resolves,`OriginalClosure.Vector.range_eq,
    `OriginalClosure.Vector.replacement_bit,`OriginalClosure.Vector.loop_two,`OriginalClosure.Vector.vector_write,
    `OriginalClosure.Vector.tags,`OriginalClosure.Vector.step_eq,`OriginalClosure.Vector.vector_step,
    `OriginalClosure.Vector.scalar_step,`OriginalClosure.Vector.harness_step,`OriginalClosure.Vector.returned,
    `OriginalClosure.Vector.polynomial,`OriginalClosure.Vector.native_polynomial]
  for name in names do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  for root in [`OriginalClosure.Vector.polynomial,`OriginalClosure.Vector.native_polynomial] do
    OriginalClosure.ValueAudit.requirePaths root
      [`OriginalClosure.Vector.vector_step,`OriginalClosure.Vector.vector_table,`OriginalClosure.Vector.step_eq,
       `OriginalClosure.Vector.tags,`OriginalClosure.Vector.observed_eq,`OriginalClosure.Vector.loop_two,
       `OriginalClosure.Vector.body_parsed,`OriginalClosure.Vector.slices_parsed,`OriginalClosure.Vector.range_eq,
       `OriginalClosure.Vector.replacement_bit,`OriginalClosure.Vector.vector_write,`OriginalClosure.Vector.resolves,
       `OriginalClosure.Vector.diagram_parsed,`OriginalClosure.Scalar.wordAt,`SemanticFP.Arm.sourceBinary,
       `SemanticFP.FFTError.enclosures,`SemanticFP.FFTError.polynomial]
      [`SemanticFP.FFTError.vectorPolynomial]
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Vector.workload_closure
    [`OriginalClosure.Vector.vector_step,`OriginalClosure.Vector.loop_two,`SemanticFP.FFT.vectorBody,
     `SemanticFP.FFT.step_correct,`SemanticFP.produced_word] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Vector.two_lane_states
    [`OriginalClosure.Vector.vector_step,`SemanticFP.operate_eq_reference,`SemanticFP.Arm.binary_source_agrees,
     `SemanticFP.FFT.lane_flags] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Vector.native_polynomial
    [`OriginalClosure.FFTNativeSuffix.result,`OriginalClosure.FFTNativeSuffix.returned,
     `OriginalClosure.FFTApplication.fetchedStep] []
end OriginalClosure.Vector

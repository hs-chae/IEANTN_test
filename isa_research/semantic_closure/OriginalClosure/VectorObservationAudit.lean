import OriginalClosure.VectorGapObservation
import OriginalClosure.VectorFirstReadback
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let vg := `OriginalClosure.VectorGap
  let vf := `OriginalClosure.VectorFirst
  let audit (root : Name) (deps : List Name) := do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {root}: {axioms}"
    logInfo m!"CHECKED {root}: {(← getConstInfo root).type}\nAXIOMS {axioms}"
    OriginalClosure.ValueAudit.requirePaths root deps []
  audit (vg ++ `classified_count) [vg ++ `factor,vg ++ `fields,vg ++ `reconstruct,`Arm64.simdThreeSameFpMnemonic]
  audit (vg ++ `raw_count) [`OriginalClosure.MaskCardinality.card]
  audit (vg ++ `original_choices) [vg ++ `original_trace,vg ++ `trace,`Arm64.stepEffects,`Arm64.nonDitDataVals]
  audit (vg ++ `workload) [vg ++ `native,vg ++ `effect,vg ++ `refusal,vg ++ `decode_original,vg ++ `trace,
    `HOLBridge.Physical.threeSameFP_structure,`OriginalClosure.FloatingAbsence.vector_separation]
  let checkpoints := (List.range 207).map fun i => Name.str `FreshFP.FFTCore s!"h{i / 12}_{i}"
  audit (vf ++ `source_first) ([vf ++ `segment,vf ++ `join] ++ checkpoints)
  audit (vf ++ `scheduled) [vf ++ `source_first,`OriginalClosure.FirstReadback.realizes,`OriginalClosure.RawAddFFT.vector_preserves]
  audit (vf ++ `readback) [vf ++ `source_first,`OriginalClosure.FirstReadback.reflects,
    `FreshFP.FFTCore.strictFFTValues,`SemanticFP.FFTError.vectorResult,`OriginalClosure.RawAddFFT.vector_preserves]
  audit (vf ++ `continues) [`SemanticFP.FFT.step_correct,`OriginalClosure.RawAddFFT.vector_preserves]

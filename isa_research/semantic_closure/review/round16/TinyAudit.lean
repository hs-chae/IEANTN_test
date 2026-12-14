import TinyExamples
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let mark (root : Name) (paths : List Name) := do
    OriginalClosure.ValueAudit.requirePaths root paths []
    let axioms ← Lean.collectAxioms root
    unless axioms.all ([`propext,`Quot.sound,`Classical.choice].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  mark `ExactTiny.accepted [`ExactTiny.on_lattice,`ExactTiny.normal_value,`ExactTiny.round_exact,
    `SemanticFP.UnpackSource.fixed_status,`SemanticFP.UnpackSource.cases64,
    `SemanticFP.NaNSource.absent_on_finite,`SemanticFP.OperandBody.stmt_eq,`SemanticFP.OperandBody.finite_add,
    `SemanticFP.NormalizeSource.normalization_spec,`SemanticFP.NormalizeSource.program,
    `SemanticFP.RoundSource.finish,`SemanticFP.ModeSource.default_even,`SemanticFP.RegisterSource.controls_eq,
    `SemanticFP.RegisterSource.a64,`SemanticFP.Clause.eval]
  mark `ExactTiny.every_subnormal [`ExactTiny.accepted,`ExactTiny.on_lattice]
  mark `ExactTiny.returned_value [`SemanticFP.UnpackSource.cases64,`ExactTiny.bits_fields]
  mark `ExactTiny.old_fails [`ExactTiny.disjoint,`SemanticFP.admitted_iff_return,`SemanticFP.Arm.binary_source_agrees]
  mark `ExactTiny.scalar_real_word [`ExactTiny.scalar_new,`ExactTiny.new_lane,`OriginalClosure.Scalar.Raw.decode,
    `SemanticFP.RoundSource.finish,`SemanticFP.UnpackSource.unpack]
  mark `ExactTiny.vector_real_word [`ExactTiny.vector_new,`ExactTiny.new_lane,`OriginalClosure.Vector.resolves,
    `SemanticFP.RoundSource.finish,`SemanticFP.Arm.sourceBinary]
  mark `ExactTiny.scalar_preserves [`ExactTiny.preserve_success,`ExactTiny.old_fails]
  mark `ExactTiny.fft_preserves [`ExactTiny.preserve_success,`ExactTiny.old_fails]

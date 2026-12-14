import OverflowTie
import OverflowPhysical
import OverflowExamples
import OverflowMixed
import OverflowMutation
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let mark (root : Name) (wanted : List Name) (banned : List Name := []) := do
    OriginalClosure.ValueAudit.requirePaths root wanted banned
    let axioms ← Lean.collectAxioms root
    unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  mark `AddOverflow.accepted [`SemanticFP.UnpackSource.fixed_status,`SemanticFP.NaNSource.absent_on_finite,
    `SemanticFP.OperandBody.finite_add,`SemanticFP.OperandBody.stmt_eq,`AddOverflow.round_large,
    `SemanticFP.NormalizeSource.normalization_spec,`SemanticFP.RoundSource.finish,`SemanticFP.ModeSource.default_even,
    `SemanticFP.magnitude_characterization,`AddOverflow.parsePolicy,`AddOverflow.parsed,`SemanticFP.SpecialSource.encode_eq,
    `SemanticFP.RegisterSource.a64_eq,`SemanticFP.StatusSource.process_eq]
    [`ExactTiny.every_subnormal,`AddOverflow.plus_tie,`AddOverflow.minus_tie]
  mark `AddOverflow.classified [`AddOverflow.large_word,`AddOverflow.accepted,`AddOverflow.disjoint,`ExactTiny.returned_nearest,
    `SemanticFP.word_accurate,`ExactTiny.returns_iff]
  mark `AddOverflow.scalar_normal [`OriginalClosure.Scalar.Raw.decode,`AddOverflow.classified,`AddOverflow.scalar_result]
  mark `AddOverflow.vector_normal [`OriginalClosure.Vector.resolve,`AddOverflow.classified,`AddOverflow.vector_result]
  mark `AddOverflow.vector_low_large [`AddOverflow.classified,`AddOverflow.large_word,`AddOverflow.vector_result]
  mark `AddOverflow.vector_high_large [`AddOverflow.classified,`AddOverflow.large_word,`AddOverflow.vector_result]
  mark `AddOverflow.zero_error_overflows [`AddOverflow.round_large,`AddOverflow.effect_eq,`AddOverflow.parsePolicy]
  mark `AddOverflow.tie_arithmetic [`SemanticFP.Clause.tieEven_eval,`SemanticFP.Arm.exponent,`SemanticFP.Arm.roundMantissa]
  mark `AddOverflow.distinguish [`AddOverflow.decoded_mutants,`AddOverflow.parsePolicy,`AddOverflow.effect,`SemanticFP.SpecialSource.encode]
  mark `AddOverflow.scalar_physical [`OriginalClosure.Scalar.wordAt,`AddOverflow.plus_tie,`AddOverflow.scalar_result]
  mark `AddOverflow.vector_physical [`OriginalClosure.Scalar.wordAt,`OriginalClosure.Vector.resolves,`AddOverflow.plus_tie,`AddOverflow.minus_tie]
  mark `AddOverflow.scalar_status [`AddOverflow.status_observer,`AddOverflow.scalar_result]
  mark `AddOverflow.vector_status [`AddOverflow.status_observer,`AddOverflow.vector_result]
  mark `AddOverflow.tie_even [`AddOverflow.large_word,`ExactTiny.on_lattice,`SemanticFP.tie_even_word,`AddOverflow.preserves]

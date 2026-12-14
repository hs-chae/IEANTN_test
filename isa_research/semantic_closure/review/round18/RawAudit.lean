import NaNCount
import RawPhysical
import RawInvalid
import RawInexact
import RawControls
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let mark (root : Name) (wanted : List Name) (banned : List Name := []) := do
    OriginalClosure.ValueAudit.requirePaths root wanted banned
    let axioms ← Lean.collectAxioms root
    unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  mark `RawAdd.raw_total [`RawAdd.source_eq,`SemanticFP.UnpackSource.fixed_status,`SemanticFP.NaNSource.priorities,
    `SemanticFP.NaNSource.quiet_eq,`SemanticFP.OperandBody.select_eq,`SemanticFP.OperandBody.stmt_eq,
    `RawAdd.finite_total,`RawAdd.grid,`ExactTiny.round_exact,`SemanticFP.RoundSource.round_agrees,
    `AddOverflow.round_large,`SemanticFP.RegisterSource.a64_eq] [`RawAdd.preserves,`RawAdd.vector_site]
  mark `RawAdd.preserves [`RawAdd.standard_result,`RawAdd.old_round,`RawAdd.tiny_word,`RawAdd.overflow_round,`AddOverflow.accepted]
  mark `RawAdd.correct_finite [`SemanticFP.returned_word_is_nearest,`RawAdd.tiny_value,`RawAdd.cancellation]
  mark `RawAdd.ties_even [`SemanticFP.returned_word_tie_even,`RawAdd.grid,`RawAdd.correct_overflow]
  mark `RawAdd.swap_iff [`RawAdd.quiet_injective,`RawAdd.source_eq,`RawAdd.special_swap,`RawAdd.nan_eq]
  mark `RawAdd.exact_count [`RawAdd.swap_iff,`RawAdd.populations,`Finset.offDiag_card]
  mark `RawAdd.invalid_observer [`RawAdd.finite_total,`RawAdd.source_eq,`RawAdd.invalid]
  mark `RawAdd.vector_invalid [`RawAdd.invalid_observer,`RawAdd.vector_result]
  mark `RawAdd.scalar_total [`OriginalClosure.Scalar.Raw.decode,`RawAdd.raw_total,`RawAdd.scalar_result]
  mark `RawAdd.vector_total [`OriginalClosure.Vector.resolve,`RawAdd.raw_total,`RawAdd.vector_result]
  mark `RawAdd.scalar_site [`OriginalClosure.Scalar.wordAt,`RawAdd.second_signal,`RawAdd.scalar_result]
  mark `RawAdd.vector_site [`OriginalClosure.Scalar.wordAt,`RawAdd.lower_two_units,`RawAdd.second_signal,`RawAdd.vector_result]
  mark `RawAdd.different_payloads [`RawAdd.reverse_parses,`RawAdd.frozen_word,`SemanticFP.NaNSource.selectParser,`SemanticFP.NaNSource.quiet_eq]
  mark `RawAdd.controls [`SemanticFP.UnpackSource.read_status,`ExactTiny.exact_ufe,`ExactTiny.exact_ixe]
  mark `RawAdd.finite_ixc [`RawAdd.tiny_sticky,`RawAdd.normal_round,`SemanticFP.rounded_word_value,
    `SemanticFP.Arm.mantissa_formula,`SemanticFP.RoundSource.round_agrees]

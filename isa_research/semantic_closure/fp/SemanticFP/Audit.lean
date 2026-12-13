import SemanticFP.Reals
import SemanticFP.Nearest
import SemanticFP.RangeBounds
import SemanticFP.FFTError
import SemanticFP.NuError
import Lean.Util.FoldConsts

#check SemanticFP.round_eq_real
#check SemanticFP.operate_eq_reference
#check SemanticFP.compare_eq_reference
#check SemanticFP.FFT.step_correct
#check SemanticFP.Nu.step_correct
#check SemanticFP.Process.firstWrite
#check SemanticFP.Nu.firstReturn
#check SemanticFP.Nu.actual_thresholds
#check SemanticFP.FFTError.scalarPolynomial
#check SemanticFP.FFTError.vectorPolynomial
#print axioms SemanticFP.returned_word_is_nearest
#print axioms SemanticFP.returned_word_tie_even
#print axioms SemanticFP.produced_word
#print axioms SemanticFP.correct_word
#print axioms SemanticFP.nearest_even_grid
#print axioms SemanticFP.OperandBody.special_according_to_source
#print axioms SemanticFP.OperandBody.source_guards
#print axioms SemanticFP.RegisterSource.a64_eq
#print axioms SemanticFP.RegisterSource.handler_fields
#print axioms SemanticFP.UnpackSource.subnormal_range
#print axioms SemanticFP.NaNSource.quiet_eq
#print axioms SemanticFP.SpecialSource.encode_eq
#print axioms SemanticFP.RoundSource.round_agrees
#print axioms SemanticFP.NormalizeSource.normalization_total
#print axioms SemanticFP.RoundSource.pack_eq
#print axioms SemanticFP.UnpackSource.cases64
#print axioms SemanticFP.UnpackSource.project_zero
#print axioms SemanticFP.UnpackSource.read_status
#print axioms SemanticFP.StatusSource.process_eq
#print axioms SemanticFP.CompareSource.full_eq
#print axioms SemanticFP.Guard.source_parses
#print axioms SemanticFP.Arm.binary_source_agrees
#print axioms SemanticFP.exact_range_of_admissible
#print axioms SemanticFP.round_eq_real
#print axioms SemanticFP.normalization_terminates
#print axioms SemanticFP.normalization_unique
#print axioms SemanticFP.operate_eq_reference
#print axioms SemanticFP.compare_eq_reference
#print axioms SemanticFP.Nu.strictNuError
#print axioms SemanticFP.Nu.actual_thresholds
#print axioms SemanticFP.Process.firstWrite
#print axioms SemanticFP.FFTError.scalarPolynomial
#print axioms SemanticFP.FFTError.vectorPolynomial


namespace SemanticFP.Audit
open Lean Meta Elab Command

/-- Only declaration values are traversed. A named theorem appearing solely in a
declaration's type or import list does not satisfy this audit. -/
private partial def closure (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen
    else
      let children := ((env.find? n).bind fun info => info.value? true).map Expr.getUsedConstants
      closure env ((children.getD #[]).toList ++ rest) (seen.insert n)

private def audit (root : Name) (targets : List Name) (excluded : List Name) : MetaM Unit := do
  let reached := closure ((← getEnv).setExporting false) [root] {}
  for t in targets do
    unless reached.contains t do throwError "no proof-value path: {root} to {t}"
    logInfo m!"VALUE {root} reaches {t}"
  for t in excluded do
    if reached.contains t then throwError "unwanted proof-value path: {root} to {t}"
    logInfo m!"VALUE {root} excludes {t}"

run_cmd liftTermElabM do
  let arithmetic := [
    `SemanticFP.produced_word,`SemanticFP.correct_word,`SemanticFP.returned_word_is_nearest,`SemanticFP.nearest_all_normal_binades,
    `SemanticFP.returned_word_tie_even,`SemanticFP.rounded_word_value,`SemanticFP.nearest_even_grid,
    `SemanticFP.OperandBody.select_eq,`SemanticFP.OperandBody.source_guards,`SemanticFP.OperandBody.body_fields,
    `SemanticFPInput.rowsFPAdd,`SemanticFPInput.rowsFPSub,`SemanticFPInput.rowsFPMul,`SemanticFPInput.rowsFPDiv,
    `SemanticFP.RegisterSource.a64_eq,`SemanticFP.RegisterSource.handler_fields,
    `SemanticFP.RegisterSource.controls_eq,`SemanticFPInput.fieldsFPCR,`SemanticFPInput.fieldsFPSR,
    `SemanticFP.NaNSource.process_none_of_admitted,`SemanticFP.UnpackSource.accepted_value,
    `SemanticFP.NaNSource.priorities,`SemanticFPInput.rowsFPProcessNaNs,
    `SemanticFP.SpecialSource.zero_eq,`SemanticFPInput.rowsFPZero,
    `SemanticFP.RoundSource.round_agrees,`SemanticFP.RoundSource.pack,`SemanticFP.RoundSource.pack_eq,
    `SemanticFP.NormalizeSource.normalization_spec,`SemanticFP.NormalizeSource.normalization_total,
    `SemanticFP.RoundSource.source_parses,`SemanticFP.NormalizeSource.source_parses,
    `SemanticFP.ModeSource.default_even,`SemanticFPInput.rowsFPRoundingMode,
    `SemanticFPInput.rowsFPDecodeRounding,`SemanticFPInput.rowsFPRound,
    `SemanticFP.UnpackSource.operand_eq,`SemanticFP.UnpackSource.project_zero,
    `SemanticFP.UnpackSource.cases64,`SemanticFP.UnpackSource.source_parses,
    `SemanticFPInput.rowsFPUnpackBase,`SemanticFPInput.rowsFPUnpack,
    `SemanticFP.UnpackSource.zero_status,`SemanticFP.StatusSource.process_eq,
    `SemanticFP.StatusSource.source_parses,`SemanticFPInput.rowsFPProcessException,
    `SemanticFP.Guard.selection,`SemanticFP.Guard.parse,`SemanticFPInput.addGuardLines,
    `SemanticFPInput.subGuardLines,`SemanticFPInput.mulGuardLines,`SemanticFPInput.divGuardLines,`SemanticFP.Arm.binary_source_agrees,`SemanticFP.Arm.finiteBody,
    `SemanticFPInput.addLine,`SemanticFPInput.subLine,`SemanticFPInput.mulLine,`SemanticFPInput.divLine,
    `SemanticFP.Clause.parseArithmetic,`SemanticFP.operate_eq_reference,`SemanticFP.round_eq_reference,
    `SemanticFP.normalized_leading,`SemanticFPInput.rawRoundingAssignment,
    `SemanticFPInput.raw_parses,`SemanticFP.Clause.parse]
  let fft := [`SemanticFP.FFTError.enclosures,`SemanticFP.FFTError.polynomial,
    `SemanticFP.FFT.step_correct,`FFTWPoly.ExactEndpoint.all17_enclosed]
  let reject := [`FFTWPoly.ExactEndpoint.mathematical_endpoint,`sorryAx]
  audit `SemanticFP.FFTError.scalarPolynomial (arithmetic ++ fft ++
    [`SemanticFP.Process.firstWrite,`SemanticFP.Process.writeArgumentsAtFirst,
     `ScalarProcess.processTrace]) reject
  audit `SemanticFP.FFTError.vectorPolynomial (arithmetic ++ fft ++
    [`SemanticFP.FFT.vectorBody,`FreshFP.FFTCore.strictFFTBody]) reject
  audit `SemanticFP.Nu.actual_thresholds (arithmetic ++ [`SemanticFP.CompareSource.fixed_eq,`SemanticFP.CompareSource.full_eq,`SemanticFPInput.rowsFPCompare,`SemanticFP.Nu.firstReturn,
    `SemanticFP.Nu.readback,`SemanticFP.Nu.return_error,`SemanticFP.compare_eq_reference,
    `SemanticFP.Arm.cond_of_success,`FreshFP.Strict.completeTrace,
    `CompilerValidation.FPSource.Certified.forward_error])
    [`FKS2Scalar.forward_error,`FKS2Scalar.poc_upper_bound,
     `FKS2Scalar.original_threshold_discrepancy,`sorryAx]
end SemanticFP.Audit

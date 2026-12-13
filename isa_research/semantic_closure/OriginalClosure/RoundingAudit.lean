import SemanticFP.Audit
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let ns := `SemanticFP
  for n in [`admissible, `admitted_iff_return, `ProducedWord, `produced_word, `returned_word_is_nearest, `returned_word_tie_even, `NormalizeSource.normalization_total, `RoundSource.round_agrees, `Nu.step_correct, `FFT.step_correct, `Process.step_correct, `Nu.strictNu, `Process.firstWrite, `FFT.vectorBody, `Nu.actual_thresholds, `FFTError.scalarPolynomial, `FFTError.vectorPolynomial] do
    let root := ns ++ n
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"

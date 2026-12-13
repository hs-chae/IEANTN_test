import OriginalClosure.HintCoverage
import OriginalClosure.FFTMask
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.Hint.complete,`OriginalClosure.Hint.outside_iff,
    `OriginalClosure.Hint.outside_count,`OriginalClosure.Hint.raw_decode,
    `OriginalClosure.Hint.original_steps,`HOLBridge.DeepMind.hint_state_effects,
    `OriginalClosure.Logical.mask_for_all,`OriginalClosure.Logical.periodic_bit,
    `OriginalClosure.Logical.normalized_action,`OriginalClosure.FFTMask.native_action,
    `OriginalClosure.FFTMask.own_step,`OriginalClosure.FFTMask.two_ticks]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom {root}: {axioms}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axioms}"

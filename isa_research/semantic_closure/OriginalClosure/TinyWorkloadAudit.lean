import OriginalClosure.TinyPhysical
import TinyMixed
import TinyFlags
import OriginalClosure.ValueAudit

namespace OriginalClosure.TinyWorkload
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.TinyWorkload.scalar_fetch,`OriginalClosure.TinyWorkload.vector_fetch,
    `OriginalClosure.TinyWorkload.keep_nu,`OriginalClosure.TinyWorkload.keep_vector,`OriginalClosure.TinyWorkload.keep_process,
    `OriginalClosure.TinyWorkload.scalar_repaired,`OriginalClosure.TinyWorkload.vector_repaired,
    `OriginalClosure.TinyWorkload.strict_return,`OriginalClosure.TinyWorkload.scalar_result,`OriginalClosure.TinyWorkload.vector_result,
    `ExactTiny.returned_value,`ExactTiny.every_subnormal,`ExactTiny.vector_low_tiny,`ExactTiny.vector_high_tiny,
    `ExactTiny.vector_both_tiny]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.TinyWorkload.scalar_repaired
    [`OriginalClosure.TinyWorkload.nu,`OriginalClosure.TinyWorkload.scalar_fetch,`RoundFifteen.scalar_no_step,
     `ExactTiny.scalar_real_word,`ExactTiny.new_lane,`ExactTiny.accepted,`ExactTiny.round_exact] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.TinyWorkload.vector_repaired
    [`OriginalClosure.TinyWorkload.vector,`OriginalClosure.TinyWorkload.fftAdd,`OriginalClosure.TinyWorkload.vector_fetch,
     `RoundFifteen.vector_no_step,`ExactTiny.vector_real_word,`ExactTiny.vector_new,`ExactTiny.round_exact] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.TinyWorkload.strict_return
    [`OriginalClosure.TinyWorkload.keep_nu,`OriginalClosure.Scalar.Raw.strict_return] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.TinyWorkload.scalar_result
    [`OriginalClosure.TinyWorkload.keep_process,`OriginalClosure.Scalar.Raw.scheduled_write] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.TinyWorkload.vector_result
    [`OriginalClosure.TinyWorkload.keep_vector,`OriginalClosure.Dup.polynomial] []
end OriginalClosure.TinyWorkload

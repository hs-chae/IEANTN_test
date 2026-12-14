import OriginalClosure.NormalAddMachine
import OverflowObserve
import OriginalClosure.ValueAudit

namespace OriginalClosure.NormalAddMachine
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.TinyWorkload.strict_site,`OriginalClosure.TinyWorkload.scalar_reference,
    `OriginalClosure.TinyWorkload.nearest_add,`OriginalClosure.NormalAddMachine.selected,
    `OriginalClosure.NormalAddMachine.preserves,`OriginalClosure.NormalAddMachine.classified,
    `OriginalClosure.NormalAddMachine.strict_return,`AddOverflow.scalar_status,`AddOverflow.vector_status]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.NormalAddMachine.classified
    [`AddOverflow.classified,`OriginalClosure.NormalAddMachine.selected,`ExactTiny.returned_nearest,
     `ExactTiny.returned_value,`AddOverflow.round_large,`AddOverflow.large_word,`AddOverflow.infinity,
     `OriginalClosure.Scalar.Raw.decode,`ExactTiny.scalarWith] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.NormalAddMachine.strict_return
    [`OriginalClosure.NormalAddMachine.scheduled,`OriginalClosure.NormalAddMachine.preserves,
     `OriginalClosure.TinyWorkload.scalar_reference,`OriginalClosure.ImmediateFloat.result,
     `OriginalClosure.Scalar.Raw.strict_return] []
end OriginalClosure.NormalAddMachine

import OriginalClosure.NormalVectorMachine
import OriginalClosure.ValueAudit

namespace OriginalClosure.NormalVectorMachine
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for root in [`OriginalClosure.NormalVectorMachine.instruction,`OriginalClosure.NormalVectorMachine.tiny_source,
      `OriginalClosure.NormalVectorMachine.total,`OriginalClosure.NormalVectorMachine.status,
      `OriginalClosure.NormalVectorMachine.polynomial] do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.NormalVectorMachine.polynomial
    [`OriginalClosure.NormalVectorMachine.keep,`OriginalClosure.NormalVectorMachine.tiny_source,
     `OriginalClosure.NormalVectorMachine.table,`AddOverflow.fft_preserve,`OriginalClosure.TinyWorkload.vector_result] []
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.NormalVectorMachine.status
    [`AddOverflow.vector_status,`AddOverflow.status_observer,`AddOverflow.classified,
     `AddOverflow.round_large,`ExactTiny.returned_nearest,`OriginalClosure.Vector.resolve] []
end OriginalClosure.NormalVectorMachine

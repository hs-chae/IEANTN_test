import LCMClosure.RawStep
import OriginalClosure.Logical
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`LCMClosure.Store.native_decode,`LCMClosure.Store.independent_decode,
    `LCMClosure.Store.raw_project_iff,`LCMClosure.Store.original_step,`LCMClosure.Store.checked_step,
    `LCMClosure.Store.common_successors,`LCMClosure.fresh_coverage,`LCMClosure.store_guard,
    `OriginalClosure.Logical.normalize_decode]
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom {root}: {axs}"
    let decl ← getConstInfo root
    logInfo m!"CHECKED {root}: {decl.type}\nAXIOMS {axs}"

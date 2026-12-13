import ScalarProcess.Result
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in [`ScalarProcess.processTrace, `ScalarProcess.accessorReturn,
      `ScalarProcess.inheritedCaller, `ScalarProcess.outputReturn, `ScalarProcess.writeArguments,
      `ScalarProcess.syscallWord, `ScalarProcess.processFirstWrite] do
    let ax ← collectAxioms n
    unless ax.all (allowed.contains ·) do throwError "Unexpected axioms: {ax}"
    logInfo m!"{n} {ax}"

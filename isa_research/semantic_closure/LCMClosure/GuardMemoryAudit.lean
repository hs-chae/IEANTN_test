import LCMClosure.GuardMemory
import OriginalClosure.ValueAudit

namespace LCMClosure.GuardMemory
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`LCMClosure.GuardMemory.readback,`LCMClosure.GuardMemory.first,`LCMClosure.GuardMemory.cover,
    `LCMClosure.GuardMemory.historical,`LCMClosure.GuardMemory.altered]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `LCMClosure.GuardMemory.historical
    [`LCMClosure.GuardMemory.first,`LCMClosure.GuardMemory.readback,`RoundEight.SourceReturn.complete_memory,
     `RoundFourteen.transmitted_readback,`RoundFourteen.guard_cover,`RoundFourteen.original_walk,
     `AslClosure.Ports.Pages.first_returns,`AslClosure.tick,`BinaryLCM.quantitative_of_finite]
    [`RoundFourteen.historical,`LCMClosure.quantitative]
end LCMClosure.GuardMemory

import EarlyReturn.Consumer
import EarlyReturn.Offside
import EarlyReturn.Rebuild

namespace EarlyReturn.Image
open Lean Meta Elab Command

open Rebuild

set_option maxRecDepth 65536 in
set_option maxHeartbeats 18000000 in
run_cmd liftTermElabM do
  let mem : Memo := ({} : Memo).insert ``AslClosure.Legacy.run (some (``Consumer.run,``Consumer.run_function))
  let mem := mem.insert ``BinaryLCM.ASL.Offside.Code.run (some (``Control.run,``Control.function_eq))
  let (map,some _) ← rebuild `EarlyReturn.Image [`AslClosure,`BinaryLCM.ASL,`BinaryLCM.LanguageReference] ``AslClosure.tick mem | throwError "no actual tick path into the return evaluator"
  logInfo m!"{(map.toList.filter (·.2.isSome)).length} source-machine definitions or substitutions"

end EarlyReturn.Image

namespace EarlyReturn
open BinaryLCM BinaryLCM.Reference

noncomputable def tick := Image.«AslClosure.tick»
theorem tick_eq : tick = AslClosure.tick := Image.«AslClosure.tick».agrees

theorem first_returns (s : State) (entry : ValidEntry s) :
    ∃ before after, Post tick s before ∧ Post tick (AslClosure.Ports.Pages.enter s) after ∧
      after.mem = AslClosure.Ports.Pages.withPages before.mem ∧ readback after = reference ∧ readback before = reference := by
  rw [tick_eq]
  exact AslClosure.Ports.Pages.first_returns s entry

end EarlyReturn

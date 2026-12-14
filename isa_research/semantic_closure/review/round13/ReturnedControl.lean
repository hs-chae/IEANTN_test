import OriginalClosure.FPControlApplication
import OriginalClosure.ValueAudit
namespace RoundThirteen
open FreshFP SemanticFP OriginalClosure

/-- The threshold and forward error concern the value obtained by a caller
    using an arbitrary history-dependent selection of the permitted choices. -/
theorem scheduled_return (schedule : Nat → Strict.State → Bool) (offset : Nat) :
    ∃ t, Scalar.follow FPControl.nuStep schedule offset 12245 Strict.nuStart=some t ∧
      t.pc=0x430010 ∧ t.v[0]! = 0x3ea54461706c938b ∧ t.fpsr=16 ∧
      (∃ d, Arm.unpack64 t.v[0]! = some d ∧ |(d.real : ℝ)-FKS2Numerics.v1.nuAsympE30|≤(1:ℝ)/10^15) ∧
      (63376:ℝ)/10^11 < FKS2Numerics.v1.nuAsympE30 ∧ FKS2Numerics.v1.nuAsympE30≤(6339:ℝ)/10^10 := by
  obtain ⟨t,p⟩ := Nu.firstReturn
  have source := FPControl.transfer p
  exact ⟨t,Scalar.every_schedule_returns source schedule offset,FPControl.readback source⟩

end RoundThirteen

open Lean Meta Elab Command
run_cmd liftTermElabM do
  if (← getEnv).header.moduleNames.contains `IEANTN.Nodes.Lcm.v2.Conclusions then
    throwError "unrelated LCM conclusions were imported by the FP review"
  let root := `RoundThirteen.scheduled_return
  let yes := [`OriginalClosure.FPControl.transfer,`OriginalClosure.FPControl.recover,
    `OriginalClosure.FPControl.valid_step,`OriginalClosure.FPControl.readback,
    `OriginalClosure.FPControl.cmpStep,`OriginalClosure.FPControl.selStep,
    `OriginalClosure.FPControl.run,`SemanticFP.Nu.readback,`SemanticFP.Nu.return_error,
    `SemanticFP.Nu.returned_thresholds,`SemanticFP.Nu.firstReturn,`OriginalClosure.Scalar.every_schedule_returns,
    `CompilerValidation.FPSource.Certified.forward_error]
  let no := [`SemanticFP.Nu.actual_thresholds,`SemanticFP.Nu.strictNuError,
    `OriginalClosure.FPControl.strict_bound]
  for n in yes++no do unless (←getEnv).contains n do throwError "unloaded {n}"
  OriginalClosure.ValueAudit.requirePaths root yes no
  let axs ← collectAxioms root
  unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected {axs}"
  logInfo m!"AXIOMS {root} {axs}"

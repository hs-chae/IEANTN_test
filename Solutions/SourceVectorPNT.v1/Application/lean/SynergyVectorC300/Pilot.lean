/- Parametric execution of the actual new C suffix, not a certificate checker.
Unused initialized low fields are arbitrary; the whole application is separate. -/
import SynergyVectorC300.FamilyAPI
import Lean.Util.CollectAxioms
open Lean Meta Elab Tactic
namespace SynergyVectorC300.Pilot
open ScopedC ScopedC.Machine ScopedNumerical
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section

theorem execution : FamilyAPI.ExactRow 0 := by
  intro lowC lowD
  unfold Budget.run
  run_tac do
    let goal←getMainGoal
    let target←goal.getType
    let args:=target.getAppArgs
    unless target.getAppFn.isConstOf ``Eq && args.size==3 do
      throwError "expected exact new U300 source suffix equality"
    goal.assign (←mkEqRefl args[1]!)

#print axioms execution
end
end SynergyVectorC300.Pilot

/- Exact actual C U300 suffix executions. Both initialized low fields remain
arbitrary; numerical guard/word results are proved by the actual source evaluator. -/
import SynergyVectorC300.FamilyAPI
import Lean.Util.CollectAxioms
import Mathlib.Tactic.IntervalCases
open Lean Meta Elab Tactic
namespace SourceVectorBudgetsV1.Block81
open ScopedC ScopedC.Machine ScopedNumerical SynergyVectorC300
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
theorem execution0 : FamilyAPI.ExactRow 648 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution0
theorem execution1 : FamilyAPI.ExactRow 649 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution1
theorem execution2 : FamilyAPI.ExactRow 650 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution2
theorem execution3 : FamilyAPI.ExactRow 651 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution3
theorem execution4 : FamilyAPI.ExactRow 652 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution4
theorem execution5 : FamilyAPI.ExactRow 653 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution5
theorem execution6 : FamilyAPI.ExactRow 654 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution6
theorem execution7 : FamilyAPI.ExactRow 655 := by
 intro cLo dLo
 unfold Budget.run
 run_tac do
  let goal←getMainGoal
  let target←goal.getType
  let args:=target.getAppArgs
  unless target.getAppFn.isConstOf ``Eq && args.size==3 do
   throwError "expected exact U300 source suffix equality"
  goal.assign (←mkEqRefl args[1]!)
#print axioms execution7
theorem rows (i : Nat) (lower : 648 ≤ i) (upper : i < 656) :
 FamilyAPI.ExactRow i := by
 interval_cases i
 · exact execution0
 · exact execution1
 · exact execution2
 · exact execution3
 · exact execution4
 · exact execution5
 · exact execution6
 · exact execution7
#print axioms rows
end
end SourceVectorBudgetsV1.Block81

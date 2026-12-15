/- Actual source suffix for the new unpaired L300 program. The state layout and
point prefix are reused; only the source contribution changes. A supplied next
interval is never trusted: each source execution equality must be proved. -/
import SynergyVectorC300.Bindings
import SynergyMomentCHi.BudgetProposed
namespace SynergyVectorC300.Budget
open ScopedC ScopedC.Syntax ScopedC.Machine ScopedNumerical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

abbrev before := SynergyMomentCHi.Budget.before
abbrev afterW := SynergyMomentCHi.Budget.afterW
abbrev afterProposed := SynergyMomentCHi.BudgetProposed.afterProposed

def statements : List Stmt := loopStatements.drop 4 |>.take 5
@[irreducible] def run (total : ProofBox) (i : Nat) (c d : ProofBox) :
    Option ArraySourceExecute.Outcome :=
  ArraySourceExecute.statements SynergyC.Header.layout SynergyHeightC.FullMainPrefix.service
    128 2048 statements (before total i c d)

theorem source_of_proposed_execution {total next c d : ProofBox} {i : Nat}
    (execution : run total i c d=some
      (.continuing (afterProposed total next i c d))) :
    Loops.SeqRun (ArraySourceCalls.Eval SynergyC.Header.layout SynergyHeightC.FullMainPrefix.service)
      (ArraySourceCalls.Declare SynergyC.Header.layout SynergyHeightC.FullMainPrefix.service)
      truth ArraySourceCalls.Scope statements (before total i c d)
      (.continuing (afterProposed total next i c d)) := by
  have eq : run total i c d=ArraySourceExecute.statements SynergyC.Header.layout
      SynergyHeightC.FullMainPrefix.service 128 2048 statements (before total i c d) := by
    unfold run
    rfl
  have actual := Eq.mp (congrArg (fun result=>result=some
    (.continuing (afterProposed total next i c d))) eq) execution
  exact (ArraySourceExecute.sound SynergyC.Header.layout SynergyHeightC.FullMainPrefix.service
    128 2048).2.1 statements (before total i c d)
      (.continuing (afterProposed total next i c d)) actual

#print axioms source_of_proposed_execution
end SynergyVectorC300.Budget

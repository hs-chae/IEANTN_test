import OriginalClosure.FPRawDispatch
import RawInventory

namespace OriginalClosure.FPControl.Raw
open FreshFP SemanticFP

/-- Equality of complete optional state results. Admission depends only on the independently
    specified operand classes and the decoded form; no next state is assumed. -/
theorem compare_states (choice : Bool) (s : Strict.State) (n m : Nat)
    (atPC : Nu.current strictNu strictCode s=some (.cmp n m))
    {a b} (ha : Arm.unpack64 s.v[n]! = some a) (hb : Arm.unpack64 s.v[m]! = some b) :
    step choice s=Strict.tick strictNu strictCode s := by
  have valid : Nu.nuValid s := by
    refine ⟨?_,?_⟩
    · simpa only [Nu.formatValid,atPC] using And.intro (Exists.intro a ha) (Exists.intro b hb)
    · simp [Nu.roundingValid,atPC]
  rw [same,valid_step _ _ valid]
  have index := atPC
  unfold Nu.current at index
  by_cases al : s.pc.toNat%4=0 <;>
    simp [Nu.nuStep,Nu.step,Strict.tick,al,atPC,index,CompareSource.fixed_eq,SemanticFP.compare_eq_reference]

theorem select_states (choice : Bool) (s : Strict.State) (d n m c : Nat)
    (atPC : Nu.current strictNu strictCode s=some (.select d n m c)) (cc : c=4 ∨ c=9) :
    step choice s=Strict.tick strictNu strictCode s := by
  have valid : Nu.nuValid s := by
    refine ⟨?_,?_⟩
    · simpa only [Nu.formatValid,atPC] using cc
    · simp [Nu.roundingValid,atPC]
  rw [same,valid_step _ _ valid]
  have index := atPC
  unfold Nu.current at index
  rcases cc with rfl|rfl <;> by_cases al : s.pc.toNat%4=0 <;>
    simp [Nu.nuStep,Nu.step,Strict.tick,al,atPC,index,Arm.cond_mi,Arm.cond_ls]

end OriginalClosure.FPControl.Raw

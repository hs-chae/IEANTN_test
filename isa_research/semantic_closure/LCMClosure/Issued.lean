import LCMClosure.NativeEndpoint
import Lean

namespace LCMClosure.Issued
open FreshA64 FreshA64.Application Lean Meta Elab Tactic

def Presents (s : FreshA64.State) (j p : Nat) : Prop :=
  s.pc = 0x400088 ∧ s.regs 0 = j.toUInt64 ∧ s.regs 4 = 0x420008 ∧ s.regs 11 = p.toUInt64

private theorem outputPhase (o : FreshA64.State) (m : ByteMem) (c : CodeLoaded m)
    (j : Nat) (lo p d q : Word) (f : Flags) (hj : j < 512) :
    Path (view o 0x400084 (outer j lo p d q) f m)
      (view o (if terminal p then 0x4000a0 else 0x400094)
        (outer (j+1) lo p d q) (subFlags p 89693) (write64 m (slot j) p)) := by
  run_tac
    let original := mkPrivateNameCore `ISAIndependent.Application.Route `FreshA64.Application.output
    evalTactic (← `(tactic| exact $(mkIdent original) _ _ (by assumption) _ _ _ _ _ _ (by assumption)))

/-- Every mathematical output row is reached at the actual STR, with its own
    index and prime in the raw architectural registers. -/
theorem row_writes (o : FreshA64.State) {j : Nat} {lo : Word} {ps : List Nat} (rows : Rows j lo ps)
    (m : ByteMem) (code : CodeLoaded m) (n d q : Word) (f : Flags)
    (k : Nat) (hk : k < ps.length) :
    ∃ u, Path (view o 0x400020 (outer j lo n d q) f m) u ∧ Presents u (j+k) ps[k] := by
  induction rows generalizing m n d q f k with
  | @last j lo p cap accept stopAt =>
    have zero : k = 0 := by simpa using hk
    subst k
    obtain ⟨dd,qq,ff,search⟩ := reach_store o m code j lo n d q p.toUInt64 f accept
    exact ⟨_,search.trans (ins33 _ _ _ _ code),⟨rfl,rfl,rfl,rfl⟩⟩
  | @more j lo p rest cap accept go space _ ih =>
    obtain ⟨dd,qq,ff,search⟩ := reach_store o m code j lo n d q p.toUInt64 f accept
    cases k with
    | zero => exact ⟨_,search.trans (ins33 _ _ _ _ code),⟨rfl,rfl,rfl,rfl⟩⟩
    | succ k =>
      have advance := outputPhase o m code j lo p.toUInt64 dd qq ff cap
      simp only [go,Bool.false_eq_true,ite_false] at advance
      have loaded := codeStore m code j cap p.toUInt64
      have back : Path (view o 0x400094 (outer (j+1) lo p.toUInt64 dd qq)
            (subFlags p.toUInt64 89693) (write64 m (slot j) p.toUInt64))
          (view o (if capacityTest j then 0x400020 else 0x4000a0)
            (outer (j+1) p.toUInt64 p.toUInt64 dd qq) (subFlags (j+1).toUInt64 512)
            (write64 m (slot j) p.toUInt64)) :=
        (ins37 _ _ _ _ loaded).trans ((ins38 _ _ _ _ loaded).trans (ins39 _ _ _ _ loaded))
      simp only [space,ite_true] at back
      obtain ⟨u,restPath,found⟩ := ih _ loaded _ dd qq _ k (by simpa using hk)
      exact ⟨u,search.trans (advance.trans (back.trans restPath)),by
        simpa only [Nat.add_assoc,Nat.add_comm 1,List.getElem_cons_succ] using found⟩

theorem each (s : FreshA64.State) (entry : Entry s) (i : Fin expected.length) :
    ∃ u, Path s u ∧ Presents u i expected[i.val] := by
  obtain ⟨u,reaches,found⟩ := row_writes s checked_rows s.mem entry.2.1
    (s.regs 11) (s.regs 12) (s.regs 13) (subFlags 3273 89693) i i.isLt
  exact ⟨u,(bootstrap s entry).trans reaches,by simpa only [Nat.zero_add] using found⟩

end LCMClosure.Issued

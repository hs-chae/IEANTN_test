import LCMClosure.Issued

namespace LCMClosure.PrimeTrial
open FreshA64 FreshA64.Application
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

def Tested (s : State) (p : Word) : Prop :=
  s.pc = 0x400054 ∧ s.regs 11=p ∧ s.regs 12=2

/-- Follow the descending candidate search to the first division for the
    successful candidate, even if earlier candidates were rejected. -/
theorem visit (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d q : Word) (f : Flags) (p : Word) (large : small p = false)
    (found : descend k r.low n = some p) :
    ∃ t, Path (view o 0x400048 (setTrial r n d q) f m) t ∧ Tested t p := by
  induction k generalizing n d q f with
  | zero => contradiction
  | succ k ih =>
    have head : Path (view o 0x400048 (setTrial r n d q) f m)
        (view o (if small n then 0x400084 else 0x400050) (setTrial r n d q) (subFlags n 4) m) :=
      (ins18 _ _ _ _ c).trans (ins19 _ _ _ _ c)
    by_cases sm : small n
    · simp [descend,sm] at found
      subst p; simp [sm] at large
    · simp only [sm] at head
      have start := head.trans (ins20 _ _ _ _ c)
      cases ht : trial 310 n 2 with
      | none => simp [descend,sm,ht] at found
      | some b =>
        cases b with
        | true =>
          simp [descend,sm,ht] at found
          subst p; exact ⟨_,start,rfl,rfl,rfl⟩
        | false =>
          obtain ⟨d',q',f',middle⟩ := trial_sound o r m c 310 n 2 q _ false ht
          by_cases go : above (n-1) r.low
          · simp only [descend,sm,ht,go,ite_true,Bool.false_eq_true,ite_false] at found
            have down : Path (view o 0x400074 (setTrial r n d' q') f' m)
                (view o (if above (n-1) r.low then 0x400048 else 0x400080)
                  (setTrial r (n-1) d' q') (subFlags r.low (n-1)) m) :=
              (ins29 _ _ _ _ c).trans ((ins30 _ _ _ _ c).trans (ins31 _ _ _ _ c))
            simp only [go,ite_true] at down
            obtain ⟨t,path,test⟩ := ih (n-1) d' q' _ found
            exact ⟨t,start.trans (middle.trans (down.trans path)),test⟩
          · simp [descend,sm,ht,go] at found

private theorem one (o : State) (m : ByteMem) (c : CodeLoaded m) (j : Nat)
    (lo n d q p : Word) (f : Flags) (a : Accept lo p) (large : small p=false) :
    ∃ t, Path (view o 0x400020 (outer j lo n d q) f m) t ∧ Tested t p := by
  obtain ⟨hl,hh,hr,hd⟩ := a
  have prefixPath : Path (view o 0x400020 (outer j lo n d q) f m)
      (view o 0x400048 (outer j lo (upper lo) d q) (subFlags lo (upper lo)) m) := by
    refine (ins8 _ _ _ _ c).trans ?_
    refine (ins9 _ _ _ _ c).trans ?_
    refine (ins10 _ _ _ _ c).trans ?_
    change Path (view o (if lo == 0 then _ else _) _ _ _) _
    simp only [beq_iff_eq, hl, ite_false]
    refine (ins11 _ _ _ _ c).trans ?_
    refine (ins12 _ _ _ _ c).trans ?_
    refine (ins13 _ _ _ _ c).trans ?_
    change Path (view o (if condHolds 1 (subFlags 0 (highProduct lo)) then _ else _) _ _ _) _
    rw [hh]
    refine (ins14 _ _ _ _ c).trans ?_
    refine (ins15 _ _ _ _ c).trans ?_
    refine (ins16 _ _ _ _ c).trans ?_
    refine (ins17 _ _ _ _ c).trans ?_
    change Path (view o (if condHolds 2 (subFlags lo (upper lo)) then _ else _) _ _ _) _
    rw [hr]
    exact .refl _
  obtain ⟨t,run,test⟩ := visit o (outer j lo n d q) m c 64 (upper lo) d q _ p large hd
  exact ⟨t,prefixPath.trans run,test⟩

theorem rows (o : State) {j : Nat} {lo : Word} {ps : List Nat} (r : Rows j lo ps)
    (m : ByteMem) (c : CodeLoaded m) (n d q : Word) (f : Flags)
    (k : Nat) (hk : k < ps.length) (large : small ps[k].toUInt64=false) :
    ∃ t, Path (view o 0x400020 (outer j lo n d q) f m) t ∧ Tested t ps[k].toUInt64 := by
  induction r generalizing m n d q f k with
  | @last j lo p cap accept stopAt =>
    have zero : k=0 := by simpa using hk
    subst k; exact one o m c j lo n d q p.toUInt64 f accept large
  | @more j lo p ps cap accept go space _ ih =>
    cases k with
    | zero => exact one o m c j lo n d q p.toUInt64 f accept large
    | succ k =>
      obtain ⟨dd,qq,ff,search⟩ := reach_store o m c j lo n d q p.toUInt64 f accept
      have advance := Issued.outputPhase o m c j lo p.toUInt64 dd qq ff cap
      simp only [go,Bool.false_eq_true,ite_false] at advance
      have next := codeStore m c j cap p.toUInt64
      have back : Path (view o 0x400094 (outer (j+1) lo p.toUInt64 dd qq)
            (subFlags p.toUInt64 89693) (write64 m (slot j) p.toUInt64))
          (view o (if capacityTest j then 0x400020 else 0x4000a0)
            (outer (j+1) p.toUInt64 p.toUInt64 dd qq) (subFlags (j+1).toUInt64 512)
            (write64 m (slot j) p.toUInt64)) :=
        (ins37 _ _ _ _ next).trans ((ins38 _ _ _ _ next).trans (ins39 _ _ _ _ next))
      simp only [space,ite_true] at back
      obtain ⟨t,path,test⟩ := ih _ next _ dd qq _ k (by simpa using hk) large
      exact ⟨t,search.trans (advance.trans (back.trans path)),test⟩

theorem each (s : State) (entry : Entry s) (i : Fin expected.length) :
    ∃ t, Path s t ∧ Tested t expected[i.val].toUInt64 := by
  have all : ∀ i : Fin expected.length, small expected[i.val].toUInt64=false := by decide +kernel
  obtain ⟨t,path,test⟩ := rows s checked_rows s.mem entry.2.1 (s.regs 11) (s.regs 12) (s.regs 13)
    (subFlags 3273 89693) i i.isLt (all i)
  exact ⟨t,(bootstrap s entry).trans path,test⟩

end LCMClosure.PrimeTrial

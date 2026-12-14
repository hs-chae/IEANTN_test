import TrialRun
namespace RoundSix
open FreshA64 FreshA64.Application FreshTransfer LCMClosure.PrimeTrial
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def preserved (s : State) := (s.regs 1,s.regs 2,s.regs 3,s.regs 4,s.regs 30)

private theorem frame_site (s : State) (i : Fin 41) :
    preserved (exec (freshInstr i.val) s)=preserved s := by
  fin_cases i <;> first | rfl | (simp only [preserved,exec,freshInstr,eval,applyEffect]; split <;> rfl)

theorem frame_path {a b : State} (path : Path a b) (code : CodeLoaded a.mem) :
    preserved b=preserved a ∧ CodeLoaded b.mem := by
  induction path with
  | refl => exact ⟨rfl,code⟩
  | cons _ _ checks _ ih =>
    obtain ⟨i,h⟩ := checked_edge _ _ code (checks tight tight_OK)
    obtain ⟨eq,c⟩ := ih h.loaded
    exact ⟨eq.trans (h.exec ▸ frame_site _ i),c⟩

private def snapshot (s : State) : Regs :=
  ⟨s.regs 0,s.regs 8,s.regs 9,s.regs 10,s.regs 11,s.regs 12,s.regs 13⟩

private theorem snapshot_eq (a s : State) (ent : Entry a) (frame : preserved s=preserved a)
    {p : Word} (test : Tested s p) :
    view s 0x400054 (setTrial (snapshot s) p 2 (s.regs 13)) s.flags s.mem = s := by
  rcases ent with ⟨_,_,_,r1,r2,r3,r4,r30⟩
  simp only [preserved,Prod.mk.injEq] at frame
  obtain ⟨e1,e2,e3,e4,e30⟩ := frame
  rcases test with ⟨loc,r11,r12⟩
  have file : (setTrial (snapshot s) p 2 (s.regs 13)).file s.regs=s.regs := by
    funext k
    simp only [Regs.file,setTrial,snapshot,beq_iff_eq]
    split_ifs <;> subst_vars <;> simp_all
  unfold view
  rw [file,←loc]

theorem fresh_reached (a : State) (ent : Entry a) (i : Fin expected.length) (j : Nat)
    (two : 2≤j) (sq : j*j≤expected[i.val]) :
    ∃ u, Path a u ∧ u.pc=0x400054 ∧ u.regs 11=expected[i.val].toUInt64 ∧
      (u.regs 12).toNat=j ∧ expected[i.val]%j≠0 := by
  obtain ⟨t,path,test⟩ := LCMClosure.PrimeTrial.each a ent i
  obtain ⟨frame,code⟩ := frame_path path ent.2.1
  obtain ⟨accepted,small,_⟩ := checked_trial i
  obtain ⟨u,rest,loc,x,y,rem⟩ := trial_site t (snapshot t) t.mem code 310
    expected[i.val].toUInt64 2 (t.regs 13) t.flags accepted j (by decide) two (small ▸ sq)
  rw [snapshot_eq a t ent frame test] at rest
  exact ⟨u,path.trans rest,loc,x,y,small ▸ rem⟩

end RoundSix

import Measured

namespace RoundFourteen
open FreshA64 FreshA64.Application
set_option maxRecDepth 65536

def trialLog : Nat → Word → Word → List Event
  | 0, _, _ => []
  | k+1,n,d => ⟨.test,n,d⟩ ::
    if remainder n d == 0 then [] else ⟨.guard,n,d+1⟩ ::
    if again n d then trialLog k n (d+1) else []

def descLog : Nat → Word → Word → List Event
  | 0, _, _ => []
  | k+1,lo,n => if small n then [] else trialLog 310 n 2 ++
    (if trial 310 n 2 == some false && above (n-1) lo then descLog k lo (n-1) else [])

def rowLog (lo : Word) := ⟨Site.bound,0xffffffffffffffff + lo*126,125⟩ :: descLog 64 lo (upper lo)
def rowsLog : Word → List Nat → List Event
  | _, [] => []
  | lo, p::ps => rowLog lo ++ rowsLog p.toUInt64 ps

theorem measured_trial (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d q : Word) (f : Flags) (b : Bool) (h : trial k n d = some b) :
    ∃ d' q' f', Walk (trialLog k n d) (view o 0x400054 (setTrial r n d q) f m)
      (view o (if b then 0x400084 else 0x400074) (setTrial r n d' q') f' m) := by
  induction k generalizing d q f with
  | zero => contradiction
  | succ k ih =>
    have first : Walk [⟨.test,n,d⟩] (view o 0x400054 (setTrial r n d q) f m)
        (view o (if remainder n d == 0 then 0x400074 else 0x400060)
          (setTrial r n d (remainder n d)) f m) := by
      exact (ins21 o (setTrial r n d q) f m c).trans ((ins22 _ _ _ _ c).trans (ins23 _ _ _ _ c))
    by_cases hz : remainder n d == 0
    · simp only [trial, hz, ite_true, Option.some.injEq] at h
      subst b
      exact ⟨_, _, _, by simpa [trialLog,hz] using first⟩
    · simp only [hz, Bool.false_eq_true, ite_false] at first
      have second : Walk [⟨.guard,n,d+1⟩] (view o 0x400060 (setTrial r n d (remainder n d)) f m)
          (view o (if again n d then 0x400054 else 0x400070)
            (setTrial r n (d+1) (quotient n (d+1))) (subFlags (d+1) (quotient n (d+1))) m) := by
        exact (ins24 o (setTrial r n d (remainder n d)) f m c).trans ((ins25 o (setTrial r n (d+1) (remainder n d)) f m c).trans ((ins26 _ _ _ _ c).trans (ins27 _ _ _ _ c)))
      by_cases ha : again n d
      · simp only [trial, hz, ite_false, ha, ite_true] at h
        obtain ⟨d', q', f', tail⟩ := ih (d+1) _ _ h
        simp only [ha,ite_true] at second
        exact ⟨d',q',f',by simpa [trialLog,hz,ha] using first.trans (second.trans tail)⟩
      · simp [trial,hz,ha] at h
        obtain rfl : b = true := by simpa using h
        simp only [ha,ite_false] at second
        exact ⟨_,_,_,by simpa [trialLog,hz,ha] using first.trans (second.trans (ins28 _ _ _ _ c))⟩

theorem measured_desc (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d q : Word) (f : Flags) (p : Word) (h : descend k r.low n = some p) :
    ∃ d' q' f', Walk (descLog k r.low n) (view o 0x400048 (setTrial r n d q) f m)
      (view o 0x400084 (setTrial r p d' q') f' m) := by
  induction k generalizing n d q f with
  | zero => contradiction
  | succ k ih =>
    have head : Walk [] (view o 0x400048 (setTrial r n d q) f m)
        (view o (if small n then 0x400084 else 0x400050) (setTrial r n d q) (subFlags n 4) m) :=
      (ins18 _ _ _ _ c).trans (ins19 _ _ _ _ c)
    by_cases sm : small n
    · simp [descend, sm] at h
      subst p
      exact ⟨d,q,_,by simpa [descLog,sm] using head⟩
    · simp only [sm,ite_false] at head
      have start := head.trans (ins20 _ _ _ _ c)
      cases ht : trial 310 n 2 with
      | none => simp [descend,sm,ht] at h
      | some b =>
        obtain ⟨d',q',f',middle⟩ := measured_trial o r m c 310 n 2 q _ b ht
        cases b with
        | true =>
          simp [descend,sm,ht] at h
          subst p
          exact ⟨_,_,_,by simpa [descLog,sm,ht] using start.trans middle⟩
        | false =>
          by_cases ha : above (n-1) r.low
          · simp [descend,sm,ht,ha] at h
            have down : Walk [] (view o 0x400074 (setTrial r n d' q') f' m)
                (view o (if above (n-1) r.low then 0x400048 else 0x400080)
                  (setTrial r (n-1) d' q') (subFlags r.low (n-1)) m) :=
              (ins29 _ _ _ _ c).trans ((ins30 _ _ _ _ c).trans (ins31 _ _ _ _ c))
            simp only [ha,ite_true] at down
            obtain ⟨dn,qn,fn,tail⟩ := ih (n-1) d' q' _ h
            exact ⟨dn,qn,fn,by simpa [descLog,sm,ht,ha] using start.trans (middle.trans (down.trans tail))⟩
          · simp [descend,sm,ht,ha] at h

end RoundFourteen

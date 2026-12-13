import ISAIndependent.Application.Trial

namespace FreshA64.Application

def small (n : Word) := condHolds 3 (subFlags n 4)
def above (n low : Word) := condHolds 3 (subFlags low n)

def descend : Nat → Word → Word → Option Word
  | 0, _, _ => none
  | k+1, low, n =>
    if small n then some n
    else match trial 310 n 2 with
    | some true => some n
    | some false => if above (n-1) low then descend k low (n-1) else none
    | none => none

theorem descend_sound (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d q : Word) (f : Flags) (p : Word) (h : descend k r.low n = some p) :
    ∃ d' q' f', Path (view o 0x400048 (setTrial r n d q) f m)
      (view o 0x400084 (setTrial r p d' q') f' m) := by
  induction k generalizing n d q f with
  | zero => contradiction
  | succ k ih =>
    have head : Path (view o 0x400048 (setTrial r n d q) f m)
        (view o (if small n then 0x400084 else 0x400050) (setTrial r n d q) (subFlags n 4) m) :=
      (ins18 _ _ _ _ c).trans (ins19 _ _ _ _ c)
    by_cases sm : small n
    · simp [descend, sm] at h
      subst p
      exact ⟨d, q, _, by simpa [sm] using head⟩
    · simp only [sm, ite_false] at head
      have start := head.trans (ins20 _ _ _ _ c)
      cases ht : trial 310 n 2 with
      | none => simp [descend, sm, ht] at h
      | some b =>
        obtain ⟨d', q', f', middle⟩ := trial_sound o r m c 310 n 2 q _ b ht
        cases b with
        | true =>
          simp [descend, sm, ht] at h
          subst p
          exact ⟨_, _, _, start.trans middle⟩
        | false =>
          by_cases ha : above (n-1) r.low
          · simp [descend, sm, ht, ha] at h
            have down : Path (view o 0x400074 (setTrial r n d' q') f' m)
                (view o (if above (n-1) r.low then 0x400048 else 0x400080)
                  (setTrial r (n-1) d' q') (subFlags r.low (n-1)) m) :=
              (ins29 _ _ _ _ c).trans ((ins30 _ _ _ _ c).trans (ins31 _ _ _ _ c))
            simp only [ha, ite_true] at down
            obtain ⟨dn, qn, fn, tail⟩ := ih (n-1) d' q' _ h
            exact ⟨dn, qn, fn, start.trans (middle.trans (down.trans tail))⟩
          · simp [descend, sm, ht, ha] at h

end FreshA64.Application

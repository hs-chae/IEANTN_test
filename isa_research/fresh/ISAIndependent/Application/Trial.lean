import ISAIndependent.Application.Steps

namespace FreshA64.Application

def setTrial (r : Regs) (n d q : Word) : Regs :=
  {r with candidate := n, divisor := d, scratch := q}
def quotient (n d : Word) : Word := if d == 0 then 0 else n / d
def remainder (n d : Word) : Word := n - quotient n d * d
def again (n d : Word) : Bool := condHolds 9 (subFlags (d+1) (quotient n (d+1)))

def trial : Nat → Word → Word → Option Bool
  | 0, _, _ => none
  | k+1, n, d =>
    if remainder n d == 0 then some false
    else if again n d then trial k n (d+1) else some true

theorem trial_sound (o : State) (r : Regs) (m : ByteMem) (c : CodeLoaded m)
    (k : Nat) (n d q : Word) (f : Flags) (b : Bool) (h : trial k n d = some b) :
    ∃ d' q' f', Path (view o 0x400054 (setTrial r n d q) f m)
      (view o (if b then 0x400084 else 0x400074) (setTrial r n d' q') f' m) := by
  induction k generalizing d q f with
  | zero => contradiction
  | succ k ih =>
    have first : Path (view o 0x400054 (setTrial r n d q) f m)
        (view o (if remainder n d == 0 then 0x400074 else 0x400060)
          (setTrial r n d (remainder n d)) f m) := by
      refine (ins21 _ _ _ _ c).trans ?_
      refine (ins22 _ _ _ _ c).trans ?_
      exact ins23 _ _ _ _ c
    by_cases hz : remainder n d == 0
    · simp only [trial, hz, ite_true, Option.some.injEq] at h
      subst b
      exact ⟨_, _, _, by simpa only [hz, ite_true, Bool.false_eq_true, ite_false] using first⟩
    · simp only [hz, Bool.false_eq_true, ite_false] at first
      have second : Path (view o 0x400060 (setTrial r n d (remainder n d)) f m)
          (view o (if again n d then 0x400054 else 0x400070)
            (setTrial r n (d+1) (quotient n (d+1))) (subFlags (d+1) (quotient n (d+1))) m) := by
        refine (ins24 _ _ _ _ c).trans ?_
        refine (ins25 _ _ _ _ c).trans ?_
        refine (ins26 _ _ _ _ c).trans ?_
        exact ins27 _ _ _ _ c
      by_cases ha : again n d
      · simp only [trial, hz, ite_false, ha, ite_true] at h
        obtain ⟨d', q', f', tail⟩ := ih (d+1) _ _ h
        exact ⟨d', q', f', first.trans ((by simpa only [ha, ite_true] using second : Path _ _).trans tail)⟩
      · simp [trial, hz, ha] at h
        have hb : b = true := by simpa using h
        subst b
        refine ⟨d+1, quotient n (d+1), subFlags (d+1) (quotient n (d+1)), first.trans ?_⟩
        refine (second.trans ?_)
        simp only [ha, ite_false]
        exact ins28 _ _ _ _ c

end FreshA64.Application

import FreshFP.Strict

namespace FreshFP.Strict

theorem trace_append (im : Image) (ops : Array (Option Op)) (n m : Nat)
    (s t u : State) (a : trace im ops n s = some t) (b : trace im ops m t = some u) :
    trace im ops (n+m) s = some u := by
  induction n generalizing s with
  | zero => simp [trace] at a; subst s; simpa using b
  | succ n ih =>
    cases h : tick im ops s with
    | none => simp [trace,h] at a
    | some next =>
      simp [trace,h] at a
      rw [Nat.succ_add]
      simpa only [trace,h,Option.bind_some] using ih next a

def stopAt (im : Image) (ops : Array (Option Op)) (target : UInt64) : Nat → State → Option State
  | 0, s => if s.pc == target then some s else none
  | n+1, s => if s.pc == target then some s else (tick im ops s).bind (stopAt im ops target n)

theorem firstReturn (im : Image) (ops : Array (Option Op)) (target : UInt64) (fuel : Nat)
    (s t : State) (h : trace im ops fuel s = some t) (endAt : t.pc = target)
    (absent : ∀ u : State, u.pc = target → tick im ops u = none) :
    stopAt im ops target fuel s = some t := by
  induction fuel generalizing s with
  | zero => simp [trace] at h; subst t; simp [stopAt,endAt]
  | succ k ih =>
    by_cases atEnd : s.pc = target
    · simp [trace,absent s atEnd] at h
    · cases hs : tick im ops s with
      | none => simp [trace,hs] at h
      | some u =>
        simp [trace,hs] at h
        simp [stopAt,atEnd,hs,ih u h]

end FreshFP.Strict

import FreshFP.Scalar

namespace FreshFP.Scalar
open FFTCore

def runUntil (code : Array (Option Instr)) : Nat → S → Option S
  | 0,s => if s.pc == returnTo then some s else none
  | k+1,s => if s.pc == returnTo then some s else (tickIn layout code s).bind (runUntil code k)

theorem trace_first (code : Array (Option Instr)) (fuel : Nat) (s t : S)
    (h : traceIn layout code fuel s = some t) (endAt : t.pc = returnTo)
    (absent : ∀ u : S, u.pc = returnTo → tickIn layout code u = none) :
    runUntil code fuel s = some t := by
  induction fuel generalizing s with
  | zero => simp [traceIn] at h; subst t; simp [runUntil,endAt]
  | succ k ih =>
    by_cases atEnd : s.pc = returnTo
    · simp [traceIn,absent s atEnd] at h
    · cases hs : tickIn layout code s with
      | none => simp [traceIn,hs] at h
      | some u =>
        simp [traceIn,hs] at h
        simp [runUntil,atEnd,hs,ih u h]

end FreshFP.Scalar

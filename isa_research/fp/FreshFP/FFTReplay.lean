import FreshFP.FFTCore

namespace FreshFP.FFTCore

theorem appendTraceIn (l : Layout) (ops : Array (Option Instr)) (n m : Nat) (s t u : S)
    (a : traceIn l ops n s = some t) (b : traceIn l ops m t = some u) :
    traceIn l ops (n+m) s = some u := by
  induction n generalizing s with
  | zero => simp [traceIn] at a; subst s; simpa using b
  | succ n ih =>
    cases h : tickIn l ops s with
    | none => simp [traceIn,h] at a
    | some next =>
      simp [traceIn,h] at a
      rw [Nat.succ_add]
      simpa only [traceIn,h,Option.bind_some] using ih next a

end FreshFP.FFTCore

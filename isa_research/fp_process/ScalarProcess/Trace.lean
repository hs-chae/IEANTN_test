import ScalarProcess.Machine
namespace ScalarProcess
open FreshFP FFTCore

theorem append (code : Array (Option Instr)) (n m : Nat) (s t u : S)
    (a : trace code n s = some t) (b : trace code m t = some u) :
    trace code (n+m) s = some u := by
  induction n generalizing s with
  | zero =>
    simp [trace] at a
    subst s
    simpa using b
  | succ n ih =>
    cases h : step code s with
    | none => simp [trace,h] at a
    | some v =>
      simp only [trace,h,Option.bind_some] at a
      rw [Nat.succ_add]
      simpa only [trace,h,Option.bind_some] using ih v a

end ScalarProcess

import OriginalClosure.FirstReadback

namespace OriginalClosure.VectorFirst
open FreshFP SemanticFP FFTCore

abbrev boundary (s : S) := s.pc=finishedPC
abbrev first := First (FFT.step vectorLayout fftOps) (FFT.valid vectorLayout fftOps) boundary

def before : Nat → S → Bool
  | 0,_ => true
  | n+1,s => (s.pc != finishedPC) && (tick fftOps s).any (before n)

def Segment (n : Nat) (s u : S) : Prop := ∀ {m t}, first m u t → first (n+m) s t

theorem segment {s u : S} {n} (action : trace fftOps n s=some u) (live : before n s=true) :
    Segment n s u := by
  induction n generalizing s with
  | zero =>
    cases action
    intro m t tail; simpa using tail
  | succ n ih =>
    obtain ⟨pc,rest⟩ := Bool.and_eq_true_iff.mp live
    have early : ¬boundary s := by simpa [boundary] using pc
    cases h : tick fftOps s with
    | none => simp [h] at rest
    | some v =>
      obtain ⟨valid,step⟩ := FFT.step_correct vectorLayout fftOps s v h
      have suffix : Segment n v u := ih (s:=v) (by simpa [trace,traceIn,h] using action) (by simpa [h] using rest)
      intro m t tail
      rw [Nat.succ_add]
      exact .next early valid step (suffix tail)

theorem join {n m s t u} (one : Segment n s t) (two : Segment m t u) : Segment (n+m) s u := by
  intro j v tail
  rw [Nat.add_assoc]
  exact one (two tail)

end OriginalClosure.VectorFirst

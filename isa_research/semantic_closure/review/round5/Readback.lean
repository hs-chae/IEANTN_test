import OriginalClosure.FFTNativeSuffix

namespace RoundFive.FFT
open OriginalClosure.FFTNativeSuffix SemanticFP FreshFP FreshFP.FFTCore FFTWPoly
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def atStep (n : Nat) := (run n start).getD start

theorem prefix_runs (n : Fin 6) : run n start = some (atStep n) := by
  have all : ∀ j : Fin 6, (run j start).isSome = true := by decide +kernel
  have ok := all n
  unfold atStep
  cases h : run n start with
  | none => rw [h] at ok; contradiction
  | some s => rfl

private theorem failed (s : CPU) (zero : OriginalClosure.FFTNativeSuffix.coeff s 16 = some 0) :
    ¬ FFTError.Enclosed (OriginalClosure.FFTNativeSuffix.coeff s) := by
  intro enclosed
  obtain ⟨w,d,value,dec,bound⟩ := enclosed (16 : Fin 17)
  have hw := Option.some.inj (zero.symm.trans value)
  subst w
  have hd : Arm.unpack64 0 = some ⟨false,0⟩ := rfl
  rw [hd] at dec
  cases Option.some.inj dec
  exact (by decide +kernel :
    ¬ |(⟨false,0⟩ : Arm.Value).real - ExactEndpoint.exactCorrelation 16| ≤ 1/1000000000) bound

theorem observed_changes :
    (List.range 17).filter (fun i => OriginalClosure.FFTNativeSuffix.coeff start i != OriginalClosure.FFTNativeSuffix.coeff finish i) =
      [9,10,11,12,13,14,15,16] := by decide +kernel

/-- Exactly the second pair store takes the original final numerical observer
    from outside the prescribed tolerance to inside all 17 enclosures. -/
theorem store_enables_enclosure (p : Arm64.CpuProgram Unit Unit) :
    (∀ t, Arm64.Step p (atStep 3) t ↔ t=atStep 4) ∧
    ¬ FFTError.Enclosed (OriginalClosure.FFTNativeSuffix.coeff (atStep 3)) ∧
    FFTError.Enclosed (OriginalClosure.FFTNativeSuffix.coeff (atStep 4)) := by
  constructor
  · apply original
    have hs : (step (atStep 3)).isSome = true := by decide +kernel
    have four : run 4 start = step (atStep 3) := by rfl
    unfold atStep
    rw [four]
    cases h : step (atStep 3) with
    | none => rw [h] at hs; contradiction
    | some s => exact h
  · exact ⟨failed _ (by decide +kernel),FFTError.enclosures _ (by decide +kernel)⟩

theorem first_enclosed_prefix (n : Fin 6) :
    FFTError.Enclosed (OriginalClosure.FFTNativeSuffix.coeff (atStep n)) ↔ 4≤n.val := by
  have zero : ∀ j : Fin 4, OriginalClosure.FFTNativeSuffix.coeff (atStep j) 16=some 0 := by decide +kernel
  have filled : ∀ j : Fin 2, (List.range 17).mapM
      (OriginalClosure.FFTNativeSuffix.coeff (atStep (4+j.val))) = some fftwExpected.toList := by decide +kernel
  by_cases early : n.val<4
  · exact ⟨fun e => False.elim (failed _ (zero ⟨n.val,early⟩) e),fun h => False.elim (by omega)⟩
  · refine ⟨fun _ => by omega,fun _ => ?_⟩
    let j : Fin 2 := ⟨n.val-4,by have := n.isLt; omega⟩
    have eq : 4+j.val=n.val := by dsimp [j]; omega
    have final := filled j
    rw [eq] at final
    exact FFTError.enclosures _ final

#print axioms first_enclosed_prefix
#print axioms observed_changes
#print axioms store_enables_enclosure
end RoundFive.FFT

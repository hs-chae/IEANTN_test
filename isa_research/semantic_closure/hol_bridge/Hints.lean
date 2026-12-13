import DeepMind

namespace HOLBridge.DeepMind
open Arm64

/-- The imported SB action is identity on the full state, after SB's
    architectural fetch has already advanced PC. -/
theorem nop_action (S : Type) (s t : S) : nop.eval (Env.nil (φ := fun _ => S)) s t ↔ s = t :=
  Iff.rfl

theorem bti_action (S : Type) (s t : S) : bti.eval (Env.nil (φ := fun _ => S)) s t ↔ s = t :=
  Iff.rfl

theorem nop_decode : decode 0xd503201f#32 = some .nop := by decide
theorem bti_decode : decode 0xd503245f#32 = some (.hint 34#7) := by decide

theorem nop_decoded_graph (s t : State) :
    (decode 0xd503201f#32).map (fun i => execInstPure i s) = some t ↔
      nop.eval (Env.nil (φ := fun _ => State)) s.advancePC t := by
  rw [nop_decode]
  change some s.advancePC = some t ↔ s.advancePC = t
  exact ⟨Option.some.inj, congrArg some⟩

theorem bti_decoded_graph (s t : State) :
    (decode 0xd503245f#32).map (fun i => execInstPure i s) = some t ↔
      bti.eval (Env.nil (φ := fun _ => State)) s.advancePC t := by
  rw [bti_decode]
  change some s.advancePC = some t ↔ s.advancePC = t
  exact ⟨Option.some.inj, congrArg some⟩

/-- Neither selected machine word contributes an effect even when DIT is off. -/
theorem hint_effects (s t : State) :
    instEffects s t .nop = [] ∧ instEffects s t (.hint 34#7) = [] := by
  cases h : s.dit <;> simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, h]

#print axioms nop_decoded_graph
#print axioms bti_decoded_graph
#print axioms hint_effects
end HOLBridge.DeepMind

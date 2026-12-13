import Hints

namespace HOLBridge.DeepMind
open Arm64

/-- Every field of the original HINT pattern. The immediate fills bits 11..5. -/
def hintWord (f : BitVec 7) : BitVec 32 := BitVec.ofNat 32 (0xd503201f + 32 * f.toNat)

theorem hint_decode_all : ∀ f, decode (hintWord f) = some (if f = 0 then .nop else .hint f) := by
  decide +kernel

theorem hint_state_effects (f : BitVec 7) (s t : State) :
    ((decode (hintWord f)).map (fun i => execInstPure i s) = some t ↔ t = s.advancePC) ∧
    (decode (hintWord f)).map (instEffects s t) = some [] := by
  rw [hint_decode_all]
  have data (i : BitVec 7) : instEffects s t (.hint i) = [] := by
    cases hd : s.dit <;> simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, hd]
  by_cases h : f = 0
  · rw [ite_eq_left h]
    exact ⟨⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩,
      congrArg some (hint_effects s t).1⟩
  · rw [ite_eq_right h]
    exact ⟨⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩,
      congrArg some (data f)⟩

#print axioms hint_decode_all
#print axioms hint_state_effects
end HOLBridge.DeepMind

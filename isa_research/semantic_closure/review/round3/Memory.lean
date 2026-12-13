import FetchedMemory

namespace RoundThree
open Arm64 HOLBridge.StatePorts HOLBridge.SiteMemory

/-- The bytes at PC zero select the actual matched LDR or STR. The data access
    is at X4, and X0 supplies the zero index. -/
private def entry (load dit stale : Bool) (base : BitVec 64) : State where
  dit := dit
  os := {}
  regs := ⟨fun i => if i = 4 then base else if i = 11 then 0x54 else 0⟩
  mem := ⟨fun a =>
    let byte := if a = 0 then 0x8b else if a = 1 then 0x78 else
      if a = 2 then (if load then 0x60 else 0x20) else if a = 3 then 0xf8 else 0
    let attrs : LinuxVmMeta := { lazyFree := stale && decide (a = 23) }
    some (some ((if a.toNat < 4 then Perm.rx else Perm.rw), attrs), byte)⟩

private abbrev store (d : Bool) := entry false d false 16
private abbrev load (stale : Bool) := entry true false stale 16
private def afterStore (d : Bool) := success false (store d)
private def afterLoad (stale : Bool) := if stale then (load stale).setStatus (.Exception "permission fault")
  else success true (load stale)

theorem store_steps (p : Program) (d : Bool) : Step p (store d) (afterStore d) := by
  apply (step p _ _ false (by cases d <;> rfl)).mpr
  exact ⟨rfl,rfl⟩

theorem same_store_arch : dm (store false) = dm (store true) ∧
    dm (afterStore false) = dm (afterStore true) := ⟨rfl,rfl⟩

theorem store_effects (p : Program) :
    stepEffects p (store false) (afterStore false) =
      [.pc 0,.memWrite 16 8,.nonDit [84]] ∧
    stepEffects p (store true) (afterStore true) = [.pc 0,.memWrite 16 8] := by
  constructor <;> rw [trace p _ _ false rfl] <;> rfl

theorem lengths (p : Program) (d : Bool) :
    (stepEffects p (store d) (afterStore d)).length = (if d then 2 else 3) := by
  rw [trace p _ _ false (by cases d <;> rfl)]
  cases d <;> rfl

/-- Even a complete pair of native histories, supplied identically to both
    projections, cannot restore the original trace from represented states. -/
theorem history_cannot_recover (p : Program) {E : Type} (before after : E) :
    ¬ ∃ f : NativeFields E → NativeFields E → Nat, ∀ d : Bool,
      f ⟨dm (store d),before⟩ ⟨dm (afterStore d),after⟩ =
        (stepEffects p (store d) (afterStore d)).length := by
  rintro ⟨f,h⟩
  have off := h false
  have on := h true
  rw [lengths] at off on
  exact (by decide : (3:Nat) ≠ 2) (off.symm.trans on)

/-- Both states have identically protected bytes at *every* address. The single
    Linux lazyFree bit at the last byte changes the outcome of the actual LDR. -/
theorem lazy_free_changes_outcome (p : Program) :
    dm (load false) = dm (load true) ∧
    (∀ q, (load false).mem.perm q = (load true).mem.perm q) ∧
    (load false).mem.canExec (load false).pc 4 = true ∧
    (load true).mem.canExec (load true).pc 4 = true ∧
    (load false).mem.canRead 16 8 = true ∧ (load true).mem.canRead 16 8 = false ∧
    (∀ stale t, Step p (load stale) t ↔ t = afterLoad stale) ∧
    (afterLoad false).pc = 4 ∧ (afterLoad true).pc = 0 ∧
    (afterLoad true).status = .Exception "permission fault" := by
  refine ⟨rfl,fun _ => rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro stale t
  rw [step p _ _ true (by cases stale <;> rfl)]
  cases stale <;> exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem self_store_faults (p : Program) :
    let s := entry false false false 0
    s.pc = ea s ∧ s.mem.canExec s.pc 4 = true ∧
      ∀ t, Step p s t ↔ t = s.setStatus (.Exception "permission fault") := by
  refine ⟨rfl,rfl,?_⟩
  intro t
  rw [step p _ _ false rfl]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

#print axioms history_cannot_recover
#print axioms lazy_free_changes_outcome
#print axioms self_store_faults
end RoundThree

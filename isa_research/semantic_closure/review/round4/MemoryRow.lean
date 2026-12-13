import RowSimulation

namespace RoundFour.MemoryRow
open Arm64 HOLBridge.StatePorts HOLBridge.RegisterOffset HOLBridge.FamilyMemory
open HOLBridge.SiteMemory (History)

private def s : State where
  os := {}
  sp := 1
  mem := Mem.ofFn (fun a => if a=0 then 0xff else if a=1 then 0x6b else if a=2 then 0x3f
                           else if a=3 then 0xb8 else 0)
           (fun _ => some Perm.rx)

def candidate (q : BitVec 64) : NativeFields (History Unit) := ⟨{dm s with pc := q},[]⟩

/-- A single fetched W32 STR selects all possible native successor PCs. Exactly
    PC zero among these candidates relates to the sole DeepMind fault. -/
theorem arbitrary_native_pc (p : Program) (q : BitVec 64) :
    HOLBridge.RegisterOffset.nativeStep false false 31 31 31 false ⟨dm s,[]⟩ (candidate q) ∧
    ((∃ t, Step p s t ∧ Related (candidate q) t) ↔ q=0) := by
  have h := rejectedSP p s ([] : History Unit) false false 31 31 31 0
    ((fetched_bytes ..).mp (by rfl)) rfl (by decide) rfl (fun ok => (by decide : (1:Nat)%16 ≠ 0) (ok rfl))
  refine ⟨h.1 _,?_⟩
  constructor
  · rintro ⟨t,step,rel⟩
    rw [(h.2 _).mp step] at rel
    exact congrArg Arch.pc rel
  · rintro rfl
    exact ⟨_,(h.2 _).mpr rfl,rfl⟩

#print axioms arbitrary_native_pc
end RoundFour.MemoryRow

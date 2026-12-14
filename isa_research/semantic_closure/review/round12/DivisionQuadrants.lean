import DivisionReceipt
namespace RoundTwelve
open Arm64 HOLBridge HOLBridge.StatePorts HOLBridge.Physical FreshTransfer
open LCMClosure LCMClosure.PhysicalDivision
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Restore exactly the given bytes; independently select Linux status and
    instruction-fetch permission. The physical architecture forgets both. -/
def variant (s : Arm64.State) (running executable : Bool) : Arm64.State :=
  {s with
    status := if running then .Running else .Halted
    mem := Mem.ofFn s.mem.read8 (fun _ => if executable then some Perm.rx else none)}

def ThreeWay (p : Program) (a : Physical.State) (s : Arm64.State) (x : FreshA64.State) (align : Bool)
    (R : Physical.State → Physical.State → Prop) : Prop :=
  (∀ t, R a t → ∃ u v, Step p s u ∧ FreshA64.stepIn (translatedMap s.mem align) x=some v ∧
    Related t u ∧ ArchitecturalEq (project u) v) ∧
  (∀ u, Step p s u → ∃ t v, R a t ∧ FreshA64.stepIn (translatedMap s.mem align) x=some v ∧
    Related t u ∧ ArchitecturalEq (project u) v) ∧
  (∀ v, FreshA64.stepIn (translatedMap s.mem align) x=some v → ∃ t u, R a t ∧ Step p s u ∧
    Related t u ∧ ArchitecturalEq (project u) v)

/-- All four truth-table rows can use the very same physical architecture and
    independent projected state at any real trial. The checked fetch map varies. -/
theorem all_quadrants (p : Program) (s : Arm64.State) {q d} (atSite : RoundSix.AtTrial s q d)
    (live fetch align : Bool) (history : Physical.History) :
    let v := variant s live fetch
    dm v=dm s ∧ project v=project s ∧
    (CheckedDivision.Both p v (project s) align ↔ live=fetch) ∧
    ∀ R, interpret xudiv R →
      (ThreeWay p ⟨dm s,history⟩ v (project s) align R ↔ live=false ∧ fetch=false) := by
  let v := variant s live fetch
  have phys : dm v=dm s := rfl
  have proj : project v=project s := rfl
  have visible : ArchitecturalEq (project v) (project s) := proj ▸ ArchitecturalEq.refl _
  have image : v.mem.read32 v.pc=UnsignedDivision.word 11 12 13 := atSite.word
  have img := (FamilyMemory.fetched_bytes s (UnsignedDivision.word 11 12 13)).mp atSite.word
  have running : v.status=.Running ↔ live=true := by cases live <;> simp [v,variant]
  have ok : CheckedDivision.FetchOK v ↔ fetch=true := by
    change s.pc.toNat%4=0 ∧ s.pc.toNat+4≤2^48 ∧ v.mem.canExec s.pc 4=true ↔ _
    have go : v.mem.canExec 0x400054#64 4=fetch := by cases fetch <;> rfl
    rw [atSite.pc,go]
    simp only [show (0x400054#64).toNat%4=0 by decide,
      show (0x400054#64).toNat+4≤2^48 by decide,true_and]
  refine ⟨phys,proj,?_,?_⟩
  · rw [CheckedDivision.both_iff p v (project s) visible align 11 12 13 image,running,ok]
    cases live <;> cases fetch <;> decide
  · intro R spec
    have iff_three := (three p ⟨dm s,history⟩ v (project s) phys.symm visible align 11 12 13 img).2 R spec
    change _ ↔ _ at iff_three
    change ThreeWay _ _ _ _ _ _ ↔ _ at iff_three
    rw [iff_three, ne_eq,running,ok]
    cases live <;> cases fetch <;> decide

#print axioms all_quadrants
end RoundTwelve

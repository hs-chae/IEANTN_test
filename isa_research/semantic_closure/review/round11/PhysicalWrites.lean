import Prefilled
import LCMClosure.StoreLog

namespace RoundEleven
open Arm64 BinaryLCM Reference LCMClosure HOLBridge HOLBridge.StatePorts
open RoundEight.SourceReturn
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- Actual native-backed store at output index i, including the exact original physical
    successor and the history event. -/
def PhysicalIssue (entry : Reference.State) (i : Fin FreshA64.Application.expected.length)
    (h : Physical.History) : Prop :=
  ∃ before after : Reference.State, LCMClosure.Prefix NativeStore.tick entry before ∧
      before.pc=BinaryLCM.site 34 ∧ NativeStore.tick before=some after ∧
      let s : Physical.State := ⟨dm (Reference.realize before),h⟩
      ∃ t, PhysicalStoreSite.native s t ∧
        (∀ R, Physical.interpret (Physical.MemSite.original false) R → ∀ v, R s v ↔ v=t) ∧
        t.arch.bytes=after.mem.byte ∧ t.history=Physical.MemSite.event false (BinaryLCM.slot i.val)::h ∧
        DeepMind.storeGraph (BinaryLCM.slot i.val) (BitVec.ofNat 64 FreshA64.Application.expected[i.val])
          before.mem.byte t.arch.bytes

/-- The whole-second-call memory fixed point coexists with all 454 issued original physical
    stores. The scoped native-backed run records them in their actual order. -/
theorem issued_without_final_change (p : Program) (native : CpuProgram Unit Unit)
    (a : Reference.State) (valid : Reference.ValidEntry a) :
    ∃ t f tr, Post AslClosure.tick a t ∧ Reference.ValidEntry (reset a t) ∧
      RoundSix.First p (linux (reset a t)) f tr ∧ archMem f=t.mem ∧
      (∀ item ∈ RoundSeven.receipt, item ∈ RoundSeven.index tr) ∧
      (∀ i h, PhysicalIssue (reset a t) i h) ∧
      ∃ witness, StoreLog.Returns (reset a t,([] : SiteMemory.History Unit))
        (witness, ((sequentialStores reference).map (StoreLog.record (E:=Unit))).reverse) ∧
        ((sequentialStores reference).map (StoreLog.record (E:=Unit))).length=454 ∧
        Reference.readback witness=reference := by
  obtain ⟨t,u,f,tr,first,again,_,walk,_,same,pairs⟩ := same_memory_on_second_call p a valid
  obtain ⟨witness,history,_,words⟩ := StoreLog.complete native _ again ([] : SiteMemory.History Unit)
  refine ⟨t,f,tr,first,again,walk,same,pairs,fun i h => PhysicalStoreSite.issued native _ again i h,
    witness,by simpa only [List.append_nil] using history,?_,words⟩
  simp only [sequentialStores,List.length_map,List.length_zipIdx]
  decide +kernel

#print axioms issued_without_final_change
end RoundEleven

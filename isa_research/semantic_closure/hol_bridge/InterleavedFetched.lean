import InterleavedProjection

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open StructureMemory (enabled)
open FamilyMemory (bytesAt ready ready_iff fetched_bytes)

theorem total [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (p : CpuProgram O Meta) (s u : CpuState O Meta)
    (n m d : BitVec 5) (img : s.mem.read32 s.pc=word sh z ld n m d) :
    Step p s u ↔ s.status=.Running ∧ u=(if enabled s then if legal sh z then
      if checkRegSPAligned s (Reg.fromSPBits n) then
        if allowed sh ld n s then result sh z ld n m d s else s.setStatus (.Exception "permission fault")
      else s.setStatus (.Exception "SP alignment fault") else {s with status:=.Halted} else {s with status:=.Halted}) := by
  have hit := instruction sh z ld n m d
  cases hz : legal sh z
  · simpa only [StructureMemory.run,hit.2,hz,Bool.false_eq_true,↓reduceIte] using
      StructureMemory.fullStep _ p s u hit.1 img
  · simpa only [StructureMemory.run,hit.2,hz,↓reduceIte,execution _ _ _ _ _ _ _ hz] using
      StructureMemory.fullStep _ p s u hit.1 img

theorem trace (sh : Shape) (z : Element) (ld : Bool) (p : Program) (s u : Arm64.State) (n m d : BitVec 5)
    (img : s.mem.read32 s.pc=word sh z ld n m d) :
    stepEffects p s u=.pc s.pc :: (if enabled s ∧ legal sh z=true then
      StructureMemory.transferTrace true ld (wide sh) (count sh) (Reg.fromSPBits n) s u else []) := by
  have hit := instruction sh z ld n m d
  rw [StructureMemory.fullTrace _ p s u hit.1 img,hit.2]
  cases hz : legal sh z
  · simp
  · have supported : (!(bits z==3#2 && !wide sh) && (count sh==2 || count sh==3 || count sh==4))=true := by
      cases sh <;> cases z <;> first | rfl | cases hz
    simp only [and_true,↓reduceIte,Option.elim,inst,StructureMemory.interleaved_trace,supported]

#print axioms total
#print axioms trace
end HOLBridge.Physical.Interleaved

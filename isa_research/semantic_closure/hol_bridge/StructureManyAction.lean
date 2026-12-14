import StructureManyLayout

namespace HOLBridge.Physical.StructureMany
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open HOLBridge.StructureMemory (enabled finish)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 3000000

def inst (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  Instr.simdLdSt1Multi ld (wide sh) z (count sh) (Reg.fromSPBits n) wb (if wb then m else 0) d

theorem instruction (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    StructureMemory.domain (word sh ld wb n m z d) ∧
    StructureMemory.actual (word sh ld wb n m z d)=some (inst sh ld wb n m z d) := by
  refine ⟨(StructureOutside.fixed ..).mpr (by cases wb <;> simp),?_⟩
  obtain ⟨post,wide,load,op,sz,rn,rm,rt⟩ := StructureOutside.fields wb (wide sh) ld (opcode sh) z n (if wb then m else 0) d
  unfold StructureMemory.actual word
  rw [post,wide,load,op,sz,rn,rm,rt]
  cases sh <;> rfl

def allowed [VmMeta Meta] (sh : Shape) (ld : Bool) (n : BitVec 5) (s : CpuState O Meta) :=
  if ld then s.mem.canRead ((dm s).regs n) (size sh) else s.mem.canWrite ((dm s).regs n) (size sh)

def result [VmMeta Meta] (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :=
  let a := (dm s).regs n
  let sz := SimdMemSize.ofQ (wide sh)
  let u := if ld then simdLoadRegs sz s.mem (count sh) d a s
    else s.setMem (simdStoreRegs sz s.readVReg128 (count sh) d a s.mem)
  if wb then (u.writeReg64 (Reg.fromSPBits n) (a+increment sh (dm s) m)).advancePC else u.advancePC

theorem execution [VmMeta Meta] (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (z : BitVec 2) (s : CpuState O Meta) :
    execInstPure (inst sh ld wb n m z d) s=if checkRegSPAligned s (Reg.fromSPBits n) then
      if allowed sh ld n s then result sh ld wb n m d s else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault") := by
  rw [inst,StructureMemory.contiguous]
  have num : count sh*(SimdMemSize.ofQ (wide sh)).bytes=size sh := by cases sh <;> rfl
  cases wb <;> by_cases eqn : m=31#5
  all_goals simp [StructureMemory.finish,result,allowed,increment,FamilyMemory.base_read,FamilyMemory.zr_read,
    FamilyMemory.zr,eqn,num]

private theorem finished (wb : Bool) (u : CpuState O Meta) (n : BitVec 5) (v : BitVec 64) :
    dm (if wb then (u.writeReg64 (Reg.fromSPBits n) v).advancePC else u.advancePC)=
    {dm u with pc:=(dm u).pc+4, regs:=if wb then fun j => if j=n then v else (dm u).regs j else (dm u).regs} := by
  have moved (t : CpuState O Meta) : dm t.advancePC = {dm t with pc:=(dm t).pc+4} := rfl
  cases wb
  · rfl
  · simp only [↓reduceIte,moved,Writeback.write_base]

theorem projected [VmMeta Meta] (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) (hist : History) :
    (after sh ld wb n m d ⟨dm s,hist⟩).arch=dm (result sh ld wb n m d s) := by
  unfold result
  rw [finished]
  have put (mem : Mem Meta) : dm (s.setMem mem)={dm s with bytes:=mem.read8} := rfl
  cases ld <;> simp only [after,Bool.false_eq_true,↓reduceIte,put,loaded,stored] <;> rfl

theorem advance [VmMeta Meta] (sh : Shape) (ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :
    (result sh ld wb n m d s).pc=s.pc+4 := by
  have h := projected sh ld wb n m d s []
  exact (congrArg Arch.pc h).symm


theorem total [VmMeta Meta] (sh : Shape) (ld wb : Bool) (p : CpuProgram O Meta) (s u : CpuState O Meta) (n m : BitVec 5)
    (z : BitVec 2) (d : BitVec 5) (img : s.mem.read32 s.pc=word sh ld wb n m z d) :
    Step p s u ↔ s.status=.Running ∧ u=(if enabled s then
      if checkRegSPAligned s (Reg.fromSPBits n) then
        if allowed sh ld n s then result sh ld wb n m d s else s.setStatus (.Exception "permission fault")
      else s.setStatus (.Exception "SP alignment fault") else {s with status:=.Halted}) := by
  have hit := instruction sh ld wb n m z d
  simpa only [StructureMemory.run,hit.2,execution] using StructureMemory.fullStep _ p s u hit.1 img

theorem trace (sh : Shape) (ld wb : Bool) (p : Program) (s u : Arm64.State) (n m : BitVec 5) (z : BitVec 2)
    (d : BitVec 5) (img : s.mem.read32 s.pc=word sh ld wb n m z d) :
    stepEffects p s u=.pc s.pc :: (if enabled s then
      StructureMemory.transferTrace true ld (wide sh) (count sh) (Reg.fromSPBits n) s u else []) := by
  have hit := instruction sh ld wb n m z d
  simpa only [hit.2,Option.elim,inst,StructureMemory.contiguous_trace] using StructureMemory.fullTrace _ p s u hit.1 img

#print axioms instruction
#print axioms execution
#print axioms projected
#print axioms total
#print axioms trace
end HOLBridge.Physical.StructureMany

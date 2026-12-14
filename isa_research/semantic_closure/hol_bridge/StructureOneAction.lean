import StructureOneTransfer

namespace HOLBridge.Physical.StructureOne
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open HOLBridge.StructureMemory (enabled finish)
open RegMemory (fetchWord fetchWord_iff)
set_option maxHeartbeats 3000000

def inst (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  Instr.simdLdSt1Multi ld q z 1 (Reg.fromSPBits n) wb (if wb then m else 0) d

theorem instruction (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    StructureMemory.domain (word q ld wb n m z d) ∧
    StructureMemory.actual (word q ld wb n m z d)=some (inst q ld wb n m z d) := by
  refine ⟨(StructureOutside.fixed ..).mpr (by cases wb <;> simp),?_⟩
  obtain ⟨post,wide,load,op,sz,rn,rm,rt⟩ := StructureOutside.fields wb q ld 7 z n (if wb then m else 0) d
  unfold StructureMemory.actual word
  rw [post,wide,load,op,sz,rn,rm,rt]
  rfl

def allowed [VmMeta Meta] (q ld : Bool) (n : BitVec 5) (s : CpuState O Meta) :=
  if ld then s.mem.canRead ((dm s).regs n) (width q) else s.mem.canWrite ((dm s).regs n) (width q)

def result [VmMeta Meta] (q ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :=
  let a := (dm s).regs n
  let sz := SimdMemSize.ofQ q
  let u := if ld then s.writeVReg128 d (s.mem.readSimdSized sz a)
    else s.setMem (s.mem.writeSimdSized sz a (s.readVReg128 d))
  if wb then (u.writeReg64 (Reg.fromSPBits n) (a+inc q (dm s) m)).advancePC else u.advancePC

theorem execution [VmMeta Meta] (q ld wb : Bool) (n m d : BitVec 5) (z : BitVec 2) (s : CpuState O Meta) :
    execInstPure (inst q ld wb n m z d) s=if checkRegSPAligned s (Reg.fromSPBits n) then
      if allowed q ld n s then result q ld wb n m d s else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault") := by
  rw [inst,StructureMemory.contiguous]
  cases q <;> cases ld <;> cases wb <;> by_cases eqn : m=31#5
  all_goals simp [StructureMemory.finish,result,allowed,inc,width,FamilyMemory.base_read,FamilyMemory.zr_read,
    FamilyMemory.zr,SimdMemSize.ofQ,SimdMemSize.bytes,simdLoadRegs,simdStoreRegs,eqn]

private theorem write_vector (s : CpuState O Meta) (d : BitVec 5) (v : BitVec 128) :
    dm (s.writeVReg128 d v) = {dm s with vectors:=fun j => if j=d then v else (dm s).vectors j} := by
  rfl

theorem projected [VmMeta Meta] (q ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) (hist : History) :
    (after q ld wb n m d ⟨dm s,hist⟩).arch=dm (result q ld wb n m d s) := by
  have moved (t : CpuState O Meta) : dm t.advancePC = {dm t with pc:=(dm t).pc+4} := rfl
  have memBytes : (dm s).bytes=s.mem.read8 := rfl
  have vec (j : BitVec 5) : (dm s).vectors j=s.readVReg128 j := rfl
  have finishAt (wb : Bool) (u : CpuState O Meta) (v : BitVec 64) :
      dm (if wb then (u.writeReg64 (Reg.fromSPBits n) v).advancePC else u.advancePC)=
      {dm u with pc:=(dm u).pc+4, regs:=if wb then fun j => if j=n then v else (dm u).regs j else (dm u).regs} := by
    cases wb
    · rfl
    · simp only [↓reduceIte,moved,Writeback.write_base]
  unfold result
  rw [finishAt]
  cases q <;> cases ld <;> cases wb
  all_goals simp only [↓reduceIte,Bool.false_eq_true,after,storeVec,loadVec,SimdMemSize.ofQ,
    Mem.readSimdSized,Mem.writeSimdSized,memBytes,vec,WideByteMap.read64_eq,WideByteMap.read128_eq,WideByteMap.write64_eq,
    WideByteMap.write128_eq,write_vector]
  all_goals rfl

theorem advance [VmMeta Meta] (q ld wb : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :
    (result q ld wb n m d s).pc=s.pc+4 := by
  cases q <;> cases ld <;> cases wb <;> rfl

theorem total [VmMeta Meta] (q ld wb : Bool) (p : CpuProgram O Meta) (s u : CpuState O Meta) (n m : BitVec 5)
    (z : BitVec 2) (d : BitVec 5) (img : s.mem.read32 s.pc=word q ld wb n m z d) :
    Step p s u ↔ s.status=.Running ∧ u=(if enabled s then
      if checkRegSPAligned s (Reg.fromSPBits n) then
        if allowed q ld n s then result q ld wb n m d s else s.setStatus (.Exception "permission fault")
      else s.setStatus (.Exception "SP alignment fault") else {s with status:=.Halted}) := by
  have hit := instruction q ld wb n m z d
  simpa only [StructureMemory.run,hit.2,execution] using StructureMemory.fullStep _ p s u hit.1 img

theorem trace (q ld wb : Bool) (p : Program) (s u : Arm64.State) (n m : BitVec 5) (z : BitVec 2)
    (d : BitVec 5) (img : s.mem.read32 s.pc=word q ld wb n m z d) :
    stepEffects p s u=.pc s.pc :: (if enabled s then
      StructureMemory.transferTrace true ld q 1 (Reg.fromSPBits n) s u else []) := by
  have hit := instruction q ld wb n m z d
  simpa only [hit.2,Option.elim,inst,StructureMemory.contiguous_trace] using StructureMemory.fullTrace _ p s u hit.1 img

#print axioms instruction
#print axioms execution
#print axioms projected
#print axioms total
#print axioms trace
end HOLBridge.Physical.StructureOne

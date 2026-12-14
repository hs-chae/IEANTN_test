import InterleavedStore
import StructureGraph

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open StructureOne (width)
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def inst (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) :=
  Instr.simdLdStMulti ld (wide sh) (bits z) (count sh) (Reg.fromSPBits n) (post sh) (rm sh m) d

theorem instruction (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) :
    StructureMemory.domain (word sh z ld n m d) ∧
    StructureMemory.actual (word sh z ld n m d)=(if legal sh z then some (inst sh z ld n m d) else none) := by
  refine ⟨(StructureOutside.fixed ..).mpr (by cases sh <;> simp [post,rm,triple]),?_⟩
  obtain ⟨wb,q,l,op,sz,rn,reg,rt⟩ := StructureOutside.fields (post sh) (wide sh) ld (opcode sh)
    (bits z) n (rm sh m) d
  unfold StructureMemory.actual word
  rw [wb,q,l,op,sz,rn,reg,rt]
  cases sh <;> cases z <;> rfl

def allowed [VmMeta Meta] (sh : Shape) (ld : Bool) (n : BitVec 5) (s : CpuState O Meta) :=
  if ld then s.mem.canRead ((dm s).regs n) (size sh) else s.mem.canWrite ((dm s).regs n) (size sh)

def loaded (sh : Shape) (z : Element) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) :=
  let sz := SimdMemSize.ofQ (wide sh)
  let dx := BitVec.ofNat 64 sz.bytes
  let c0 := s.mem.readSimdSized sz a
  let c1 := s.mem.readSimdSized sz (a+dx)
  let c2 := if triple sh then s.mem.readSimdSized sz (a+dx+dx) else 0
  let val := fun i => simdDeinterleaveReg (wide sh) (bits z) (count sh) i c0 c1 c2 0
  let u := (s.writeVReg128 d (val 0)).writeVReg128 (d+1#5) (val 1)
  if triple sh then u.writeVReg128 (d+2#5) (val 2) else u

def saved [VmMeta Meta] (sh : Shape) (z : Element) (d : BitVec 5) (a : BitVec 64) (s : CpuState O Meta) :=
  s.setMem (simdStoreRegs (SimdMemSize.ofQ (wide sh))
    (simdInterleaveChunk (wide sh) (bits z) (count sh) d s.readVReg128) (count sh) d a s.mem)

def result [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) (s : CpuState O Meta) :=
  let a := (dm s).regs n
  let u := if ld then loaded sh z d a s else saved sh z d a s
  if post sh then (u.writeReg64 (Reg.fromSPBits n) (a+increment sh (dm s) m)).advancePC else u.advancePC

theorem execution [VmMeta Meta] (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) (s : CpuState O Meta)
    (ok : legal sh z=true) : execInstPure (inst sh z ld n m d) s=if checkRegSPAligned s (Reg.fromSPBits n) then
    if allowed sh ld n s then result sh z ld n m d s else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault") := by
  have good : ((bits z==3#2 && !wide sh) || !(count sh==2 || count sh==3 || count sh==4))=false := by
    cases sh <;> cases z <;> first | rfl | cases ok
  have w : (SimdMemSize.ofQ (wide sh)).bytes=width (wide sh) := by cases sh <;> rfl
  have f : ¬ count sh≥4 := by cases sh <;> decide
  have incrementEq : (if rm sh m==31#5 then BitVec.ofNat 64 (count sh*(SimdMemSize.ofQ (wide sh)).bytes)
      else s.readReg64 (Reg.fromZRBits (rm sh m)))=increment sh (dm s) m ∨ post sh=false := by
    cases sh <;> by_cases h : m=31#5 <;> simp [rm,triple,post,increment,size,wide,count,FamilyMemory.zr_read,
      FamilyMemory.zr,SimdMemSize.ofQ,SimdMemSize.bytes,width,h]
  cases ld <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n) <;>
    simp only [inst,execInstPure,good,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,sp,
      FamilyMemory.base_read,f,result,allowed,loaded,saved]
  all_goals
    simp only [w,size]
    split <;> simp_all only [Bool.not_eq_true',ite_true,ite_false,Bool.false_eq_true]
  all_goals rcases incrementEq with eqn|nwb
  all_goals simp_all
  all_goals cases sh <;> rfl

end HOLBridge.Physical.Interleaved

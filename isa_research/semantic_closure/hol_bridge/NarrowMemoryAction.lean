import NarrowMemoryDecode

namespace HOLBridge.NarrowMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind

def address (half : Bool) (i : BitVec 12) (a : Arch) (n : BitVec 5) := a.regs n + offset half i
def allowed [VmMeta V] (half sign b : Bool) (s : CpuState O V) (a : BitVec 64) :=
  if sign || b then s.mem.canRead a (length half) else s.mem.canWrite a (length half)
def doneState [VmMeta V] (half sign b : Bool) (s : CpuState O V) (a : BitVec 64) (d : BitVec 5) :=
  if sign || b then
    (s.writeReg (if sign && !b then .W64 else .W32) (Reg.fromZRBits d) (s.mem.readSized (size half) sign a)).advancePC
  else (s.setMem (s.mem.writeSized (size half) a (s.readReg64 (Reg.fromZRBits d)))).advancePC

def baseEvent (half sign b : Bool) (a : BitVec 64) : Effect :=
  if sign || b then .memRead a (length half) else .memWrite a (length half)
def packed (half : Bool) (m : Mem V) (a : BitVec 64) : BitVec 64 :=
  (m.readBytes a (length half)).foldr (fun byte acc => (acc <<< 8) ||| byte.zeroExtend 64) (0#64)
private theorem packed_one (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 1)=[packed false m a] := by
  simp [packed,length,Mem.readBytes,packBytesLE]
private theorem packed_two (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 2)=[packed true m a] := by
  simp [packed,length,Mem.readBytes,packBytesLE]

theorem execution [VmMeta V] (s : CpuState O V) (half sign b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    execInstPure (action half sign b n i d) s =
    if checkRegSPAligned s (Reg.fromSPBits n) then
      (if allowed half sign b s (address half i (dm s) n) then doneState half sign b s (address half i (dm s) n) d
       else s.setStatus (.Exception "permission fault"))
    else s.setStatus (.Exception "SP alignment fault") := by
  cases half <;> cases sign <;> cases b <;> cases h : checkRegSPAligned s (Reg.fromSPBits n) <;>
    simp [action,execInstPure,checkAddrSPAligned,AddrMode.baseReg,h,evalAddrMode,address,
      FamilyMemory.base_read,allowed,length,size,doneState,MemWidth.bytes,
      Mem.readSized,Mem.writeSized,CpuState.writeReg]
  all_goals first | (split <;> simp_all) | rfl

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s u : CpuState O V) (half sign b : Bool) (n : BitVec 5)
    (i : BitVec 12) (d : BitVec 5) (raw : s.mem.read32 s.pc=word half sign b n i d) :
    Step p s u ↔ s.status=.Running ∧ u =
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        (if checkRegSPAligned s (Reg.fromSPBits n) then
          (if allowed half sign b s (address half i (dm s) n) then doneState half sign b s (address half i (dm s) n) d
           else s.setStatus (.Exception "permission fault")) else s.setStatus (.Exception "SP alignment fault"))
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action half sign b n i d) := by
        simp [CpuProgram.fetchMem,good.1,good.2,raw,decode_word]
      rw [step_of_fetch p s u _ run fetch (by cases half <;> cases sign <;> cases b <;> simp [action]),execution]
    · rw [ite_eq_right good]
      apply noFetchStep p s u run
      by_cases a : s.pc.toNat%4=0
      · exact .inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact .inl a
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

theorem inst_trace (s u : Arm64.State) (half sign b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    instEffects s u (action half sign b n i d) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed half sign b s (address half i (dm s) n) then
      baseEvent half sign b (address half i (dm s) n) :: (if s.dit then [] else
        [.nonDit [packed half (if sign || b then s.mem else u.mem) (address half i (dm s) n)]]) else [] := by
  cases grant : allowed half sign b s (address half i (dm s) n)
  all_goals cases half <;> cases sign <;> cases b <;> cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [allowed,length,address] at grant
  all_goals simp [action,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,AddrMode.baseReg,baseEvent,MemWidth.bytes,packed_one,packed_two,
    FamilyMemory.base_read,address,evalAddrMode,length,size,hd,hr,grant] <;> rfl

theorem fullTrace (p : Program) (s u : Arm64.State) (half sign b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (raw : s.mem.read32 s.pc=word half sign b n i d) :
    stepEffects p s u = .pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧
      checkRegSPAligned s (Reg.fromSPBits n)=true ∧ allowed half sign b s (address half i (dm s) n)=true then
      baseEvent half sign b (address half i (dm s) n) :: (if s.dit then [] else
        [.nonDit [packed half (if sign || b then s.mem else u.mem) (address half i (dm s) n)]]) else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases align : s.pc.toNat%4=0
  · cases e : s.mem.canExec s.pc 4 <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases h : allowed half sign b s (address half i (dm s) n) <;> simp [align,raw,decode_word,inst_trace,hr] <;> exact h
  · simp [align]

#print axioms fullStep
#print axioms fullTrace
end HOLBridge.NarrowMemory

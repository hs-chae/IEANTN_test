import ImmMemoryDecode

namespace HOLBridge.ImmediateMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.RegisterOffset (width allowed doneState baseEvent packed)

def address (w : Bool) (i : BitVec 12) (a : Arch) (n : BitVec 5) := a.regs n + offset w i

theorem execution [VmMeta V] (s : CpuState O V) (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    execInstPure (action w b n i d) s =
    if checkRegSPAligned s (Reg.fromSPBits n) then
      (if allowed w b s (address w i (dm s) n) then doneState w b s (address w i (dm s) n) d
       else s.setStatus (.Exception "permission fault"))
    else s.setStatus (.Exception "SP alignment fault") := by
  cases w <;> cases b <;> cases h : checkRegSPAligned s (Reg.fromSPBits n) <;>
    simp [action,execInstPure,checkAddrSPAligned,AddrMode.baseReg,h,evalAddrMode,address,
      FamilyMemory.base_read,allowed,width,doneState,FamilyMemory.doneState,MemWidth.bytes,
      Mem.readSized,Mem.writeSized,CpuState.readReg32,CpuState.writeReg32,CpuState.writeReg]
  all_goals first | (split <;> simp_all) | rfl

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s u : CpuState O V) (w b : Bool) (n : BitVec 5)
    (i : BitVec 12) (d : BitVec 5) (raw : s.mem.read32 s.pc=word w b n i d) :
    Step p s u ↔ s.status=.Running ∧ u =
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        (if checkRegSPAligned s (Reg.fromSPBits n) then
          (if allowed w b s (address w i (dm s) n) then doneState w b s (address w i (dm s) n) d
           else s.setStatus (.Exception "permission fault")) else s.setStatus (.Exception "SP alignment fault"))
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action w b n i d) := by
        simp [CpuProgram.fetchMem,good.1,good.2,raw,decode_word]
      rw [step_of_fetch p s u _ run fetch (by cases w <;> cases b <;> simp [action]),execution]
    · rw [ite_eq_right good]
      apply noFetchStep p s u run
      by_cases a : s.pc.toNat%4=0
      · exact .inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact .inl a
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

theorem inst_trace (s u : Arm64.State) (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    instEffects s u (action w b n i d) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed w b s (address w i (dm s) n) then
      baseEvent w b (address w i (dm s) n) :: (if s.dit then [] else
        [.nonDit [packed w (if b then s.mem else u.mem) (address w i (dm s) n)]]) else [] := by
  cases grant : allowed w b s (address w i (dm s) n)
  all_goals cases w <;> cases b <;> cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp only [allowed,width,address,Bool.false_eq_true,↓reduceIte] at grant
  all_goals simp [action,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,AddrMode.baseReg,baseEvent,MemWidth.bytes,RegisterOffset.packed_four,
    SiteMemory.packed_eight,FamilyMemory.base_read,address,evalAddrMode,width,hd,hr,grant] <;> rfl

theorem fullTrace (p : Program) (s u : Arm64.State) (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (raw : s.mem.read32 s.pc=word w b n i d) :
    stepEffects p s u = .pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧
      checkRegSPAligned s (Reg.fromSPBits n)=true ∧ allowed w b s (address w i (dm s) n)=true then
      baseEvent w b (address w i (dm s) n) :: (if s.dit then [] else
        [.nonDit [packed w (if b then s.mem else u.mem) (address w i (dm s) n)]]) else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases align : s.pc.toNat%4=0
  · cases e : s.mem.canExec s.pc 4 <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases h : allowed w b s (address w i (dm s) n) <;> simp [align,raw,decode_word,inst_trace,hr] <;> exact h
  · simp [align]

#print axioms fullStep
#print axioms fullTrace
end HOLBridge.ImmediateMemory

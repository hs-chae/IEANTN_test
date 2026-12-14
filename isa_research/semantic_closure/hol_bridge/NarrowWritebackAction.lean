import WritebackAction
import NarrowWritebackDecode
import NarrowMemoryAction

namespace HOLBridge.NarrowWriteback
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.Writeback (address newBase separate mode commute forwardPC)
open HOLBridge.NarrowMemory (size length allowed doneState baseEvent packed)
set_option maxHeartbeats 3000000

def finish [VmMeta Meta] (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O Meta) :=
  (doneState h sg b s (address pre (dm s) n i) d).writeReg64 (Reg.fromSPBits n) (newBase (dm s) n i)

theorem execution [VmMeta Meta] (s : CpuState O Meta) (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (apart : separate n d) :
    execInstPure (action pre h sg b n i d) s =
    if checkRegSPAligned s (Reg.fromSPBits n) then
      (if allowed h sg b s (address pre (dm s) n i) then finish pre h sg b n i d s
       else s.setStatus (.Exception "permission fault"))
    else s.setStatus (.Exception "SP alignment fault") := by
  cases pre <;> cases h <;> cases sg <;> cases b <;> rcases Bool.eq_false_or_eq_true (checkRegSPAligned s (Reg.fromSPBits n)) with sp|sp
  all_goals simp [action,mode,execInstPure,checkAddrSPAligned,AddrMode.baseReg,evalAddrMode,FamilyMemory.base_read,
    finish,address,newBase,allowed,size,length,doneState,MemWidth.bytes,
    Mem.readSized,Mem.writeSized,CpuState.writeReg,sp]
  all_goals split <;> simp_all [commute s n d _ _ apart,forwardPC]

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (pre h sg b : Bool)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (raw : s.mem.read32 s.pc=word pre h sg b n i d) :
    Step p s t ↔ s.status=.Running ∧ t=
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d then
        if checkRegSPAligned s (Reg.fromSPBits n) then
          if allowed h sg b s (address pre (dm s) n i) then finish pre h sg b n i d s else s.setStatus (.Exception "permission fault")
        else s.setStatus (.Exception "SP alignment fault")
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d
    · rw [ite_eq_left ok]
      have f : p.fetchMem s.mem s.pc=some (action pre h sg b n i d) := by
        rw [CpuProgram.fetchMem]
        simp only [ok.1,ok.2.1,raw,decode_word,ite_eq_left ok.2.2]
        rfl
      rw [step_of_fetch p s t _ run f (by cases h <;> cases sg <;> cases b <;> simp [action]),execution _ _ _ _ _ _ _ _ ok.2.2]
    · rw [ite_eq_right ok]
      have f : p.fetchMem s.mem s.pc=none := by
        by_cases a : s.pc.toNat%4=0
        · cases e : s.mem.canExec s.pc 4
          · simp [CpuProgram.fetchMem,a,e]
          · have alias : ¬separate n d := fun apart => ok ⟨a,e,apart⟩
            simp [CpuProgram.fetchMem,a,e,raw,decode_word,alias]
        · simp [CpuProgram.fetchMem,a]
      constructor
      · intro st
        cases st with
        | exec _ h _ => simp [f] at h
        | exec_svc _ h _ => simp [f] at h
        | halt_unmapped => rfl
      · rintro rfl
        exact .halt_unmapped run f
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

private theorem packed_one (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 1)=[packed false m a] := by
  simp [packed,length,Mem.readBytes,packBytesLE]
private theorem packed_two (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 2)=[packed true m a] := by
  simp [packed,length,Mem.readBytes,packBytesLE]

theorem inst_trace (s u : Arm64.State) (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    instEffects s u (action pre h sg b n i d) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed h sg b s (address pre (dm s) n i) then
      baseEvent h sg b (address pre (dm s) n i) :: (if s.dit then [] else
        [.nonDit [packed h (if sg || b then s.mem else u.mem) (address pre (dm s) n i)]]) else [] := by
  cases grant : allowed h sg b s (address pre (dm s) n i)
  all_goals cases pre <;> cases h <;> cases sg <;> cases b <;> cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [allowed,length,address] at grant
  all_goals simp [action,mode,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,AddrMode.baseReg,baseEvent,MemWidth.bytes,packed_one,packed_two,FamilyMemory.base_read,address,evalAddrMode,length,size,hd,hr,grant] <;> rfl

theorem fullTrace (p : Program) (s u : Arm64.State) (pre h sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (raw : s.mem.read32 s.pc=word pre h sg b n i d) :
    stepEffects p s u = .pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d ∧
      checkRegSPAligned s (Reg.fromSPBits n)=true ∧ allowed h sg b s (address pre (dm s) n i)=true then
      baseEvent h sg b (address pre (dm s) n i) :: (if s.dit then [] else
        [.nonDit [packed h (if sg || b then s.mem else u.mem) (address pre (dm s) n i)]]) else []) := by
  unfold stepEffects
  by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d
  · have f : p.fetchMem s.mem s.pc=some (action pre h sg b n i d) := by
      rw [CpuProgram.fetchMem]
      simp only [ok.1,ok.2.1,raw,decode_word,ite_eq_left ok.2.2]
      rfl
    simp only [f,inst_trace]
    rcases Bool.eq_false_or_eq_true (checkRegSPAligned s (Reg.fromSPBits n)) with sp|sp <;>
      rcases Bool.eq_false_or_eq_true (allowed h sg b s (address pre (dm s) n i)) with acc|acc <;>
      simp only [ok.1,ok.2.1,sp,acc,true_and,and_true,and_false,
        Bool.false_eq_true,Bool.false_and,Bool.true_and,↓reduceIte] <;> rw [ite_eq_left ok.2.2]
  · have f : p.fetchMem s.mem s.pc=none := by
      by_cases a : s.pc.toNat%4=0
      · cases e : s.mem.canExec s.pc 4
        · simp [CpuProgram.fetchMem,a,e]
        · have alias : ¬separate n d := fun apart => ok ⟨a,e,apart⟩
          simp [CpuProgram.fetchMem,a,e,raw,decode_word,alias]
      · simp [CpuProgram.fetchMem,a]
    rw [f,ite_eq_right (fun h => ok ⟨h.1,h.2.1,h.2.2.1⟩)]

#print axioms fullStep
#print axioms fullTrace
end HOLBridge.NarrowWriteback

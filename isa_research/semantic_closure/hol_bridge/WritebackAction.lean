import WritebackDecode
import ImmMemoryAction

namespace HOLBridge.Writeback
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.RegisterOffset (width allowed doneState baseEvent packed)
set_option maxHeartbeats 3000000

def newBase (a : Arch) (n : BitVec 5) (i : BitVec 9) := a.regs n + i.signExtend 64
def address (pre : Bool) (a : Arch) (n : BitVec 5) (i : BitVec 9) :=
  a.regs n + (if pre then i.signExtend 64 else 0)
def finish [VmMeta Meta] (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O Meta) :=
  (doneState w b s (address pre (dm s) n i) d).writeReg64 (Reg.fromSPBits n) (newBase (dm s) n i)

theorem write_base (s : CpuState O Meta) (n : BitVec 5) (v : BitVec 64) :
    dm (s.writeReg64 (Reg.fromSPBits n) v)=
      { dm s with regs:=fun j => if j=n then v else (dm s).regs j } := by
  apply congrArg (fun rs => (⟨s.pc,rs,(dm s).vectors,(dm s).flags,s.mem.read8⟩ : Arch))
  funext j
  by_cases hn : n=31#5 <;> by_cases hj : j=31#5 <;> by_cases eqn : j=n <;>
    simp_all [dm,CpuState.writeReg64,Reg.fromSPBits,RegFile.read,RegFile.write]

private theorem commute (s : CpuState O Meta) (n d : BitVec 5) (x y : BitVec 64) (ok : separate n d) :
    (s.writeReg64 (Reg.fromSPBits n) x).writeReg64 (Reg.fromZRBits d) y =
    (s.writeReg64 (Reg.fromZRBits d) y).writeReg64 (Reg.fromSPBits n) x := by
  by_cases dest : d=31#5
  · simp [CpuState.writeReg64,Reg.fromZRBits,dest]
  by_cases base : n=31#5
  · simp [CpuState.writeReg64,Reg.fromZRBits,Reg.fromSPBits,dest,base]
  have diff : d≠n := fun eqn => dest (ok eqn)
  have regs : (s.regs.write n x).write d y=(s.regs.write d y).write n x := by
    apply congrArg RegFile.mk
    funext j
    by_cases toN : j=n <;> by_cases toD : j=d <;> simp_all [RegFile.write]
  simp [CpuState.writeReg64,Reg.fromZRBits,Reg.fromSPBits,dest,base,regs]

private theorem forwardPC (s : CpuState O Meta) (n : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (Reg.fromSPBits n) v).advancePC=s.advancePC.writeReg64 (Reg.fromSPBits n) v := rfl

theorem execution [VmMeta Meta] (s : CpuState O Meta) (pre w b : Bool) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (apart : separate n d) :
    execInstPure (action pre w b n i d) s =
    if checkRegSPAligned s (Reg.fromSPBits n) then
      (if allowed w b s (address pre (dm s) n i) then finish pre w b n i d s
       else s.setStatus (.Exception "permission fault"))
    else s.setStatus (.Exception "SP alignment fault") := by
  cases pre <;> cases w <;> cases b <;> rcases Bool.eq_false_or_eq_true (checkRegSPAligned s (Reg.fromSPBits n)) with sp|sp
  all_goals simp [action,mode,execInstPure,checkAddrSPAligned,AddrMode.baseReg,evalAddrMode,FamilyMemory.base_read,
    finish,address,newBase,allowed,width,doneState,FamilyMemory.doneState,MemWidth.bytes,
    Mem.readSized,Mem.writeSized,CpuState.readReg32,CpuState.writeReg32,CpuState.writeReg,sp]
  all_goals split <;> simp_all [commute s n d _ _ apart,forwardPC]

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (pre w b : Bool)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (raw : s.mem.read32 s.pc=word pre w b n i d) :
    Step p s t ↔ s.status=.Running ∧ t=
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d then
        if checkRegSPAligned s (Reg.fromSPBits n) then
          if allowed w b s (address pre (dm s) n i) then finish pre w b n i d s else s.setStatus (.Exception "permission fault")
        else s.setStatus (.Exception "SP alignment fault")
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d
    · rw [ite_eq_left ok]
      have f : p.fetchMem s.mem s.pc=some (action pre w b n i d) := by
        rw [CpuProgram.fetchMem]
        simp only [ok.1,ok.2.1,raw,decode_word,ite_eq_left ok.2.2]
        rfl
      rw [step_of_fetch p s t _ run f (by cases w <;> cases b <;> simp [action]),execution _ _ _ _ _ _ _ ok.2.2]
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

theorem inst_trace (s u : Arm64.State) (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    instEffects s u (action pre w b n i d) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed w b s (address pre (dm s) n i) then
      baseEvent w b (address pre (dm s) n i) :: (if s.dit then [] else
        [.nonDit [packed w (if b then s.mem else u.mem) (address pre (dm s) n i)]]) else [] := by
  cases grant : allowed w b s (address pre (dm s) n i)
  all_goals cases pre <;> cases w <;> cases b <;> cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [allowed,width,address] at grant
  all_goals simp [action,mode,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,AddrMode.baseReg,baseEvent,MemWidth.bytes,RegisterOffset.packed_four,
    SiteMemory.packed_eight,FamilyMemory.base_read,address,evalAddrMode,width,hd,hr,grant] <;> rfl

theorem fullTrace (p : Program) (s u : Arm64.State) (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (raw : s.mem.read32 s.pc=word pre w b n i d) :
    stepEffects p s u = .pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d ∧
      checkRegSPAligned s (Reg.fromSPBits n)=true ∧ allowed w b s (address pre (dm s) n i)=true then
      baseEvent w b (address pre (dm s) n i) :: (if s.dit then [] else
        [.nonDit [packed w (if b then s.mem else u.mem) (address pre (dm s) n i)]]) else []) := by
  unfold stepEffects
  by_cases ok : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d
  · have f : p.fetchMem s.mem s.pc=some (action pre w b n i d) := by
      rw [CpuProgram.fetchMem]
      simp only [ok.1,ok.2.1,raw,decode_word,ite_eq_left ok.2.2]
      rfl
    simp only [f,inst_trace]
    rcases Bool.eq_false_or_eq_true (checkRegSPAligned s (Reg.fromSPBits n)) with sp|sp <;>
      rcases Bool.eq_false_or_eq_true (allowed w b s (address pre (dm s) n i)) with acc|acc <;>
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
end HOLBridge.Writeback

import RegisterGridDecode
import UnscaledAction

namespace HOLBridge.RegisterGrid
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.Unscaled (Kind allowed result reserved hint baseEvent packed)
set_option maxHeartbeats 5000000

def offset (k : Kind) (o : BitVec 3) (sh : BitVec 1) (a : Arch) (m : BitVec 5) :=
  extendVal .W64 (FamilyMemory.zr a m) (ExtendType.ofBits o) (if sh.getLsbD 0 then (sizeBits k).toNat else 0)
def address (k : Kind) (o : BitVec 3) (sh : BitVec 1) (a : Arch) (n m : BitVec 5) := a.regs n + offset k o sh a m

theorem eval_mode (s : CpuState O V) (k : Kind) (o : BitVec 3) (sh : BitVec 1) (n m : BitVec 5) :
    evalAddrMode s (mode k o sh n m)=(address k o sh (dm s) n m,none) := by
  simp [evalAddrMode,mode,address,offset,FamilyMemory.base_read,FamilyMemory.zr_read]

def checked [VmMeta V] (k : Kind) (n d : BitVec 5) (ea : BitVec 64) (s : CpuState O V) :=
  if hint k then s.advancePC else if checkRegSPAligned s (Reg.fromSPBits n) then
    if allowed k s ea then result k s ea d else s.setStatus (.Exception "permission fault")
  else s.setStatus (.Exception "SP alignment fault")

def inst (k : Kind) (d : BitVec 5) (addr : AddrMode) := (inMode k d addr).getD .nop

theorem recover (k : Kind) (d : BitVec 5) (adr : AddrMode) : inMode k d adr =
    if reserved k then none else some (inst k d adr) := by cases_enc k <;> rfl

theorem pure (k : Kind) (d : BitVec 5) (adr : AddrMode) : inst k d adr≠.system false 0#16 := by
  cases_enc k <;> simp [inst,inMode]

theorem execution [VmMeta V] (s : CpuState O V) (k : Kind) (n d : BitVec 5) (adr : AddrMode) (ea : BitVec 64)
    (base : adr.baseReg=Reg.fromSPBits n) (eval : evalAddrMode s adr=(ea,none)) (dec : reserved k=false) :
    execInstPure (inst k d adr) s=checked k n d ea s := by
  rcases Bool.eq_false_or_eq_true (allowed k s ea) with data|data
  all_goals revert data
  all_goals revert dec
  all_goals cases_enc k
  all_goals intro dec data
  all_goals
    cases sp : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [reserved] at dec
  all_goals simp [allowed,NarrowMemory.allowed,RegisterOffset.allowed,NarrowMemory.length,RegisterOffset.width] at data
  all_goals simp [inst,inMode,checked,hint,execInstPure,checkAddrSPAligned,base,eval,sp,result,allowed,NarrowMemory.allowed,RegisterOffset.allowed,
    NarrowMemory.doneState,RegisterOffset.doneState,FamilyMemory.doneState,NarrowMemory.length,RegisterOffset.width,
    NarrowMemory.size,MemWidth.bytes,Mem.readSized,Mem.writeSized,CpuState.readReg32,CpuState.writeReg32,CpuState.writeReg,
    data]

abbrev enabled [VmMeta V] (k : Kind) (o : BitVec 3) (sh : BitVec 1) (s : CpuState O V) :=
  s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ valid k o sh=true ∧ reserved k=false

theorem fetched [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) (k : Kind) (o : BitVec 3) (sh : BitVec 1)
    (n m d : BitVec 5) (raw : s.mem.read32 s.pc=word k o sh n m d) :
    p.fetchMem s.mem s.pc=(if enabled k o sh s then some (inst k d (mode k o sh n m)) else none) := by
  by_cases a : s.pc.toNat%4=0 <;> rcases Bool.eq_false_or_eq_true (s.mem.canExec s.pc 4) with ex|ex <;>
    rcases Bool.eq_false_or_eq_true (valid k o sh) with opt|opt <;> rcases Bool.eq_false_or_eq_true (reserved k) with re|re <;>
    simp [CpuProgram.fetchMem,enabled,raw,decode_word,action,recover,a,ex,re,opt]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (k : Kind) (o : BitVec 3) (sh : BitVec 1)
    (n m d : BitVec 5) (raw : s.mem.read32 s.pc=word k o sh n m d) :
    Step p s t ↔ s.status=.Running ∧ t=(if enabled k o sh s then checked k n d (address k o sh (dm s) n m) s else {s with status:=.Halted}) := by
  have f := fetched p s k o sh n m d raw
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases en : enabled k o sh s
    · rw [ite_eq_left en] at f ⊢
      rw [step_of_fetch p s t _ run f (pure k d (mode k o sh n m)),execution s _ n d _ _ rfl (eval_mode ..) en.2.2.2]
    · rw [ite_eq_right en] at f ⊢
      constructor
      · intro st
        cases st with
        | exec _ h _ => simp [f] at h
        | exec_svc _ h _ => simp [f] at h
        | halt_unmapped => rfl
      · rintro rfl
        exact .halt_unmapped run f
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

def trace (k : Kind) (n : BitVec 5) (ea : BitVec 64) (s t : Arm64.State) : List Effect :=
  if hint k then [.memRead ea 0] else if checkRegSPAligned s (Reg.fromSPBits n) && allowed k s ea then
    baseEvent k ea :: (if s.dit then [] else [.nonDit [packed k s t ea]]) else []

private theorem one (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 1)=[NarrowMemory.packed false m a] := by
  simp [NarrowMemory.packed,NarrowMemory.length,Mem.readBytes,packBytesLE]
private theorem two (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 2)=[NarrowMemory.packed true m a] := by
  simp [NarrowMemory.packed,NarrowMemory.length,Mem.readBytes,packBytesLE]

theorem inst_trace (s t : Arm64.State) (k : Kind) (n d : BitVec 5) (adr : AddrMode) (ea : BitVec 64)
    (base : adr.baseReg=Reg.fromSPBits n) (eval : evalAddrMode s adr=(ea,none)) (dec : reserved k=false) :
    instEffects s t (inst k d adr)=trace k n ea s t := by
  rcases Bool.eq_false_or_eq_true (allowed k s ea) with data|data
  all_goals revert data
  all_goals revert dec
  all_goals cases_enc k
  all_goals intro dec data
  all_goals
    cases hd : s.dit <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [reserved] at dec
  all_goals simp [allowed,NarrowMemory.allowed,RegisterOffset.allowed,NarrowMemory.length,RegisterOffset.width] at data
  all_goals simp [inst,inMode,trace,hint,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,base,eval,baseEvent,packed,NarrowMemory.baseEvent,RegisterOffset.baseEvent,MemWidth.bytes,
    one,two,RegisterOffset.packed_four,SiteMemory.packed_eight,
    allowed,RegisterOffset.allowed,NarrowMemory.allowed,RegisterOffset.width,NarrowMemory.length,NarrowMemory.size,hd,sp,data] <;> rfl

theorem fullTrace (p : Program) (s t : Arm64.State) (k : Kind) (o : BitVec 3) (sh : BitVec 1) (n m d : BitVec 5)
    (raw : s.mem.read32 s.pc=word k o sh n m d) :
    stepEffects p s t=.pc s.pc :: (if enabled k o sh s then trace k n (address k o sh (dm s) n m) s t else []) := by
  unfold stepEffects
  rw [fetched p s k o sh n m d raw]
  by_cases yes : enabled k o sh s
  · rw [ite_eq_left yes,ite_eq_left yes]
    simp only [inst_trace s t k n d _ _ rfl (eval_mode ..) yes.2.2.2]
  · rw [ite_eq_right yes,ite_eq_right yes]

#print axioms execution
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.RegisterGrid

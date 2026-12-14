import UnscaledDecode
import NarrowWritebackAction
import ImmMemoryAction

namespace HOLBridge.Unscaled
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
set_option maxHeartbeats 5000000

def address (a : Arch) (n : BitVec 5) (i : BitVec 9) := a.regs n + i.signExtend 64
def allowed [VmMeta V] (k : Kind) (s : CpuState O V) (a : BitVec 64) := match k with
  | .narrow h sg b => NarrowMemory.allowed h sg b s a
  | .wide w b => RegisterOffset.allowed w b s a
  | .outside _ _ => s.mem.canRead a 4

def result [VmMeta V] (k : Kind) (s : CpuState O V) (a : BitVec 64) (d : BitVec 5) := match k with
  | .narrow h sg b => NarrowMemory.doneState h sg b s a d
  | .wide w b => RegisterOffset.doneState w b s a d
  | .outside _ _ => (s.writeReg64 (Reg.fromZRBits d) ((s.mem.read32 a).signExtend 64)).advancePC

def reserved : Kind → Bool | .outside _ b => b | _ => false
abbrev hint (k : Kind) := k=.outside true false

def accepted [VmMeta V] (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O V) :=
  if hint k then s.advancePC
  else if checkRegSPAligned s (Reg.fromSPBits n) then
    if allowed k s (address (dm s) n i) then result k s (address (dm s) n i) d
    else s.setStatus (.Exception "permission fault")
  else s.setStatus (.Exception "SP alignment fault")

def inst (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) := (action k n i d).getD .nop

theorem some_iff (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    action k n i d = if reserved k then none else some (inst k n i d) := by cases_enc k <;> rfl

theorem pure (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : inst k n i d≠.system false 0#16 := by
  cases_enc k <;> simp [inst,action]

theorem execution [VmMeta V] (s : CpuState O V) (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (dec : reserved k=false) : execInstPure (inst k n i d) s=accepted k n i d s := by
  rcases Bool.eq_false_or_eq_true (allowed k s (address (dm s) n i)) with data|data
  all_goals revert data
  all_goals revert dec
  all_goals cases_enc k
  all_goals intro dec data
  all_goals
    cases sp : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [reserved] at dec
  all_goals simp [allowed,NarrowMemory.allowed,RegisterOffset.allowed,NarrowMemory.length,RegisterOffset.width,address] at data
  all_goals simp [inst,action,mode,accepted,hint,execInstPure,checkAddrSPAligned,AddrMode.baseReg,evalAddrMode,
    FamilyMemory.base_read,sp,result,allowed,NarrowMemory.allowed,RegisterOffset.allowed,
    NarrowMemory.doneState,RegisterOffset.doneState,FamilyMemory.doneState,NarrowMemory.length,RegisterOffset.width,
    NarrowMemory.size,MemWidth.bytes,Mem.readSized,Mem.writeSized,CpuState.readReg32,CpuState.writeReg32,CpuState.writeReg,
    address,data]

abbrev enabled [VmMeta V] (k : Kind) (s : CpuState O V) := s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ reserved k=false

theorem fetched [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) (k : Kind)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (raw : s.mem.read32 s.pc=word k n i d) :
    p.fetchMem s.mem s.pc=(if enabled k s then some (inst k n i d) else none) := by
  by_cases a : s.pc.toNat%4=0 <;> rcases Bool.eq_false_or_eq_true (s.mem.canExec s.pc 4) with ex|ex <;>
      rcases Bool.eq_false_or_eq_true (reserved k) with re|re <;>
    simp [CpuProgram.fetchMem,enabled,raw,decode_word,some_iff,a,ex,re]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (k : Kind)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (raw : s.mem.read32 s.pc=word k n i d) :
    Step p s t ↔ s.status=.Running ∧ t=(if enabled k s then accepted k n i d s else {s with status:=.Halted}) := by
  have f := fetched p s k n i d raw
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases en : enabled k s
    · rw [ite_eq_left en] at f ⊢
      rw [step_of_fetch p s t _ run f (pure k n i d),execution _ _ _ _ _ en.2.2]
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

def baseEvent (k : Kind) (a : BitVec 64) : Effect := match k with
  | .narrow h sg b => NarrowMemory.baseEvent h sg b a
  | .wide w b => RegisterOffset.baseEvent w b a
  | .outside _ _ => .memRead a 4

def packed (k : Kind) (s t : Arm64.State) (a : BitVec 64) : BitVec 64 := match k with
  | .narrow h sg b => NarrowMemory.packed h (if sg || b then s.mem else t.mem) a
  | .wide w b => RegisterOffset.packed w (if b then s.mem else t.mem) a
  | .outside _ _ => RegisterOffset.packed false s.mem a

def trace (k : Kind) (n : BitVec 5) (i : BitVec 9) (s t : Arm64.State) : List Effect :=
  let a := address (dm s) n i
  if hint k then [.memRead a 0] else if checkRegSPAligned s (Reg.fromSPBits n) && allowed k s a then
    baseEvent k a :: (if s.dit then [] else [.nonDit [packed k s t a]]) else []

private theorem one (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 1)=[NarrowMemory.packed false m a] := by
  simp [NarrowMemory.packed,NarrowMemory.length,Mem.readBytes,packBytesLE]
private theorem two (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 2)=[NarrowMemory.packed true m a] := by
  simp [NarrowMemory.packed,NarrowMemory.length,Mem.readBytes,packBytesLE]

theorem inst_trace (s t : Arm64.State) (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (dec : reserved k=false) :
    instEffects s t (inst k n i d)=trace k n i s t := by
  rcases Bool.eq_false_or_eq_true (allowed k s (address (dm s) n i)) with data|data
  all_goals revert data
  all_goals revert dec
  all_goals cases_enc k
  all_goals intro dec data
  all_goals
    cases hd : s.dit <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n)
  all_goals simp [reserved] at dec
  all_goals simp [allowed,NarrowMemory.allowed,RegisterOffset.allowed,NarrowMemory.length,RegisterOffset.width,address] at data
  all_goals simp [inst,action,mode,trace,hint,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
    checkAddrSPAligned,AddrMode.baseReg,baseEvent,packed,NarrowMemory.baseEvent,RegisterOffset.baseEvent,MemWidth.bytes,
    one,two,RegisterOffset.packed_four,SiteMemory.packed_eight,FamilyMemory.base_read,address,evalAddrMode,
    allowed,RegisterOffset.allowed,NarrowMemory.allowed,RegisterOffset.width,NarrowMemory.length,NarrowMemory.size,hd,sp,data] <;> rfl

theorem fullTrace (p : Program) (s t : Arm64.State) (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (raw : s.mem.read32 s.pc=word k n i d) :
    stepEffects p s t=.pc s.pc :: (if enabled k s then trace k n i s t else []) := by
  unfold stepEffects
  rw [fetched p s k n i d raw]
  by_cases yes : enabled k s
  · rw [ite_eq_left yes,ite_eq_left yes]; simp only [inst_trace _ _ _ _ _ _ yes.2.2]
  · rw [ite_eq_right yes,ite_eq_right yes]

#print axioms fullStep
#print axioms fullTrace
end HOLBridge.Unscaled

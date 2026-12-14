import CondDecode

namespace HOLBridge.Conditional
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr bytesAt fetched_bytes)
set_option maxHeartbeats 4000000

theorem add32 (x y : BitVec 32) : (AddWithCarry32 x y false).2=cmp false x y := source_flags x y false
theorem sub32 (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2=cmp true x y := source_flags x y true
theorem add64 (x y : BitVec 64) : (AddWithCarry64 x y false).2=cmp false x y := source_flags x y false
theorem sub64 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2=cmp true x y := source_flags x y true

def arithmetic (a : Arch) (wide sub imm : Bool) (n m : BitVec 5) :=
  if wide then cmp sub (zr a n) (if imm then m.zeroExtend 64 else zr a m)
  else cmp sub ((zr a n).truncate 32) (if imm then m.zeroExtend 32 else (zr a m).truncate 32)

def nextFlags (a : Arch) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :=
  if test c a.flags then flagBits (arithmetic a wide sub imm n m) else z

def doneState (s : CpuState O V) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :=
  (s.setPState (PState.ofBits4 (nextFlags (dm s) wide sub imm n m c z))).advancePC

theorem execution [VmMeta V] (s : CpuState O V) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    execInstPure (action wide sub imm n m c z) s = doneState s wide sub imm n m c z := by
  have flags : (dm s).flags=flagBits s.pstate := rfl
  cases wide <;> cases sub <;> cases imm <;> cases testResult : test c (flagBits s.pstate) <;>
    simp [action,RegWidth.ofBool,execInstPure,execCondCompare,evalAddSub,doneState,nextFlags,
      arithmetic,flags,test_iff,testResult,CpuState.readReg,CpuState.readReg32,FamilyMemory.zr_read,
      add32,sub32,add64,sub64,pstate_roundtrip]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (wide sub imm : Bool)
    (n m : BitVec 5) (c z : BitVec 4) (bytes : bytesAt (dm s) (word wide sub imm n m c z)) :
    Step p s t ↔ s.status=.Running ∧ t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      doneState s wide sub imm n m c z else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action wide sub imm n m c z) := by
        simp [CpuProgram.fetchMem,good.1,good.2,(fetched_bytes ..).mpr bytes,raw_decode]
      exact (step_of_fetch p s t _ run fetch (by cases imm <;> simp [action])).trans
        (congrArg (t=·) (execution ..)).to_iff
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

def leak (s : State) (wide imm : Bool) (n m : BitVec 5) : List (BitVec 64) :=
  let x := s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits n)
  if imm then [x,pstateBits s.pstate] else [x,s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits m),pstateBits s.pstate]

theorem inst_trace (s t : State) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4) :
    instEffects s t (action wide sub imm n m c z)=if s.dit then [] else [.nonDit (leak s wide imm n m)] := by
  cases imm <;> cases h : s.dit <;>
    simp [action,leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h]

theorem fullTrace (p : Program) (s t : State) (wide sub imm : Bool) (n m : BitVec 5) (c z : BitVec 4)
    (bytes : bytesAt (dm s) (word wide sub imm n m c z)) :
    stepEffects p s t=.pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.dit=false then
      [.nonDit (leak s wide imm n m)] else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases exec : s.mem.canExec s.pc 4 <;> cases h : s.dit <;>
      simp [stepEffects,CpuProgram.fetchMem,align,exec,(fetched_bytes ..).mpr bytes,raw_decode,inst_trace,h]
  · simp [stepEffects,CpuProgram.fetchMem,align]

theorem pack_numeric (p : PState) : (flagBits p).toNat=8*p.n.toNat+4*p.z.toNat+2*p.c.toNat+p.v.toNat := by
  rcases p with ⟨n,z,c,v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> rfl

#print axioms execution
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.Conditional

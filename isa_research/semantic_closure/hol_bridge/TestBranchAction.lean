import TestBranchDecode

namespace HOLBridge.TestBranch
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr bytesAt fetched_bytes)

def taken (a : Form) (st : Arch) : Bool :=
  match a with
  | .flags _ c => Conditional.test c st.flags
  | .compare wide nz _ r =>
    let val := if wide then zr st r else ((zr st r).truncate 32).zeroExtend 64
    if nz then !(val==0) else val==0
  | .bit hi nz _ r b =>
    let val := zr st r
    (if hi then val.getLsbD (32+b.toNat) else (val.truncate 32).getLsbD b.toNat)==nz

def target (a : Form) (st : Arch) := if taken a st then st.pc+offset a else st.pc+4

def doneState (s : CpuState O V) (a : Form) := s.setPC (target a (dm s))

theorem execution [VmMeta V] (s : CpuState O V) (a : Form) : execInstPure (action a) s=doneState s a := by
  have inc : s.advancePC=s.setPC (s.pc+4) := rfl
  have sel (b : Prop) [Decidable b] (x y : BitVec 64) : (if b then s.setPC x else s.setPC y)=s.setPC (if b then x else y) := by
    by_cases h : b <;> simp [h]
  cases a with
  | flags f c =>
    simp [action,execInstPure,doneState,target,taken,Conditional.test_iff,inc,sel,dm] <;> rfl
  | compare hi nz f r =>
    cases hi <;> cases nz <;> simp [action,execInstPure,doneState,target,taken,RegWidth.ofBool,
      CpuState.readReg,CpuState.readReg32,FamilyMemory.zr_read,inc,sel]
    all_goals rfl
  | bit hi nz f r b =>
    have low : b.toNat<32 := b.isLt
    cases hi <;> simp [action,execInstPure,doneState,target,taken,FamilyMemory.zr_read,inc,sel,
      BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,low]
    all_goals rfl

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (a : Form) (bytes : bytesAt (dm s) (word a)) :
    Step p s t ↔ s.status=.Running ∧ t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      doneState s a else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action a) := by
        simp [CpuProgram.fetchMem,good.1,good.2,(fetched_bytes ..).mpr bytes,raw_decode]
      exact (step_of_fetch p s t _ run fetch (by cases a <;> simp [action])).trans
        (congrArg (t=·) (execution ..)).to_iff
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

def leak (s : State) : Form → List (BitVec 64)
  | .flags .. => [pstateBits s.pstate]
  | .compare wide _ _ r | .bit wide _ _ r _ => [s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits r)]

theorem inst_trace (s t : State) (a : Form) :
    instEffects s t (action a)=if s.dit then [] else [.nonDit (leak s a)] := by
  cases a <;> cases h : s.dit <;>
    simp [action,leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h,RegWidth.ofBool]

theorem fullTrace (p : Program) (s t : State) (a : Form)
    (bytes : bytesAt (dm s) (word a)) :
    stepEffects p s t=.pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.dit=false then
      [.nonDit (leak s a)] else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases exec : s.mem.canExec s.pc 4 <;> cases h : s.dit <;>
      simp [stepEffects,CpuProgram.fetchMem,align,exec,(fetched_bytes ..).mpr bytes,raw_decode,inst_trace,h]
  · simp [stepEffects,CpuProgram.fetchMem,align]

#print axioms execution
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.TestBranch

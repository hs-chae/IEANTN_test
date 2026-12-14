import MultiplyMath

namespace HOLBridge.Multiply
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr bytesAt fetched_bytes)

def expression (k : Kind) (x y t : BitVec 64) : Int :=
  match k with
  | .acc true sub => accExpr sub x y t
  | .acc false sub => accExpr sub (x.truncate 32) (y.truncate 32) (t.truncate 32)
  | .high sg => highExpr sg x y
  | .long sub => longExpr sub (x.truncate 32) (y.truncate 32) t

def result (k : Kind) (x y t : BitVec 64) : BitVec 64 :=
  let e := expression k x y t
  if width k then BitVec.ofInt 64 e else (BitVec.ofInt 32 e).zeroExtend 64

def doneState (s : CpuState O V) (k : Kind) (n m d a : BitVec 5) :=
  let arch := dm s
  (s.writeReg64 (Reg.fromZRBits d) (result k (zr arch n) (zr arch m) (zr arch a))).advancePC

theorem execution [VmMeta V] (s : CpuState O V) (k : Kind) (n m d a : BitVec 5) :
    execInstPure (action k n m d a) s = doneState s k n m d a := by
  cases k with
  | acc hi sub =>
    cases hi <;> cases sub <;>
      simp [action,op,ra,width,execInstPure,execDataProc3,RegWidth.ofBool,CpuState.writeReg,
        CpuState.writeReg32,CpuState.readReg32,doneState,result,expression,acc_value,FamilyMemory.zr_read]
  | high sg =>
    cases sg <;> simp [action,op,ra,width,execInstPure,execDataProc3,RegWidth.ofBool,CpuState.writeReg,
      doneState,result,expression,high_unsigned_word,high_signed,FamilyMemory.zr_read]
  | long sub =>
    cases sub <;> simp [action,op,ra,width,execInstPure,execDataProc3,RegWidth.ofBool,CpuState.writeReg,
      CpuState.readReg32,doneState,result,expression,long_value,FamilyMemory.zr_read]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (k : Kind)
    (n m d a : BitVec 5) (bytes : bytesAt (dm s) (word k n m d a)) :
    Step p s t ↔ s.status=.Running ∧ t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      doneState s k n m d a else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action k n m d a) := by
        simp [CpuProgram.fetchMem,good.1,good.2,(fetched_bytes ..).mpr bytes,raw_decode]
      exact (step_of_fetch p s t _ run fetch (by simp [action])).trans
        (congrArg (t=·) (execution ..)).to_iff
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

def leak (s : State) (k : Kind) (n m a : BitVec 5) : List (BitVec 64) :=
  match k with
  | .acc hi _ => [s.readReg (RegWidth.ofBool hi) (Reg.fromZRBits n),s.readReg (RegWidth.ofBool hi) (Reg.fromZRBits m),
      s.readReg (RegWidth.ofBool hi) (Reg.fromZRBits a)]
  | .long _ => [s.readReg .W32 (Reg.fromZRBits n),s.readReg .W32 (Reg.fromZRBits m),s.readReg64 (Reg.fromZRBits a)]
  | .high _ => [s.readReg .W64 (Reg.fromZRBits n),s.readReg .W64 (Reg.fromZRBits m),0]

theorem inst_trace (s t : State) (k : Kind) (n m d a : BitVec 5) :
    instEffects s t (action k n m d a)=if s.dit then [] else [.nonDit (leak s k n m a)] := by
  cases k with
  | acc hi sub =>
    cases sub <;> cases h : s.dit <;> simp [action,op,ra,width,leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h]
  | long sub =>
    cases sub <;> cases h : s.dit <;> simp [action,op,ra,width,leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h]
  | high sg =>
    cases sg <;> cases h : s.dit <;> simp [action,op,ra,width,leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h,RegWidth.ofBool] <;> rfl

theorem fullTrace (p : Program) (s t : State) (k : Kind) (n m d a : BitVec 5)
    (bytes : bytesAt (dm s) (word k n m d a)) :
    stepEffects p s t=.pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.dit=false then
      [.nonDit (leak s k n m a)] else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases exec : s.mem.canExec s.pc 4 <;> cases h : s.dit <;>
      simp [stepEffects,CpuProgram.fetchMem,align,exec,(fetched_bytes ..).mpr bytes,raw_decode,inst_trace,h]
  · simp [stepEffects,CpuProgram.fetchMem,align]

#print axioms execution
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.Multiply

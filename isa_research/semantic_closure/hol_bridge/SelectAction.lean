import SelectDecode
import CondAction

namespace HOLBridge.Select
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (zr bytesAt fetched_bytes)
set_option maxHeartbeats 3000000

def value (inv inc holds : Bool) (x y : BitVec n) : BitVec n :=
  if holds then x else if inv then (if inc then -y else ~~~y) else (if inc then y+1 else y)

def number (inv inc holds : Bool) (x y : BitVec n) : Nat :=
  if holds then x.toNat else if inv then
    (if inc then (2^n-y.toNat)%2^n else 2^n-1-y.toNat)
  else (if inc then (y.toNat+1)%2^n else y.toNat)

def numberTypes : String → Type
  | "A" => Nat
  | _ => Prop

def numberGraph (inv inc holds : Bool) (x y v : BitVec n) : Prop :=
  frame.eval (Env.nil (φ := numberTypes)) v.toNat (number inv inc holds x y) True True

theorem numberGraph_iff (inv inc holds : Bool) (x y v : BitVec n) (pos : 0<n) :
    numberGraph inv inc holds x y v ↔ v=value inv inc holds x y := by
  refine (Logic.frame_iff numberTypes v.toNat (number inv inc holds x y) True True).trans ?_
  have eq : (value inv inc holds x y).toNat=number inv inc holds x y := by
    cases holds <;> cases inv <;> cases inc <;>
      simp [value,number,BitVec.toNat_neg,BitVec.toNat_not,BitVec.toNat_add,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.one_lt_two_pow_iff.mpr (Nat.ne_of_gt pos))]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (h.1.trans eq.symm),fun e => ⟨e ▸ eq,rfl⟩⟩

def doneState (s : CpuState O V) (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :=
  let holds := Conditional.test c (flagBits s.pstate)
  (if wide then s.writeReg64 (Reg.fromZRBits d)
      (value inv inc holds (s.readReg64 (Reg.fromZRBits n)) (s.readReg64 (Reg.fromZRBits m)))
   else s.writeReg32 (Reg.fromZRBits d)
      (value inv inc holds (s.readReg32 (Reg.fromZRBits n)) (s.readReg32 (Reg.fromZRBits m)))).advancePC

theorem execution [VmMeta V] (s : CpuState O V) (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    execInstPure (action wide inv inc n m d c) s=doneState s wide inv inc n m d c := by
  cases wide <;> cases inv <;> cases inc <;> cases h : Conditional.test c (flagBits s.pstate) <;>
    simp [action,CondSelectOp.ofBits,value,RegWidth.ofBool,execInstPure,execCondSelect,doneState,
      Conditional.test_iff,h,CpuState.readReg,CpuState.writeReg,CpuState.writeReg32,BitVec.sub_eq_add_neg]
  all_goals congr 3 <;> bv_normalize

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (wide inv inc : Bool)
    (n m d : BitVec 5) (c : BitVec 4) (bytes : bytesAt (dm s) (word wide inv inc n m d c)) :
    Step p s t ↔ s.status=.Running ∧ t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      doneState s wide inv inc n m d c else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action wide inv inc n m d c) := by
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

theorem inst_trace (s t : State) (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4) :
    instEffects s t (action wide inv inc n m d c)=if s.dit then [] else [.nonDit (Conditional.leak s wide false n m)] := by
  cases h : s.dit <;>
    simp [action,Conditional.leak,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h]

theorem fullTrace (p : Program) (s t : State) (wide inv inc : Bool) (n m d : BitVec 5) (c : BitVec 4)
    (bytes : bytesAt (dm s) (word wide inv inc n m d c)) :
    stepEffects p s t=.pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.dit=false then
      [.nonDit (Conditional.leak s wide false n m)] else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases exec : s.mem.canExec s.pc 4 <;> cases h : s.dit <;>
      simp [stepEffects,CpuProgram.fetchMem,align,exec,(fetched_bytes ..).mpr bytes,raw_decode,inst_trace,h]
  · simp [stepEffects,CpuProgram.fetchMem,align]

#print axioms numberGraph_iff
#print axioms execution
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.Select

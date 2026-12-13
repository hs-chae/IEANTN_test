import HintSimulation
import WordBus

namespace HOLBridge.SiteMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Ports

def raw (load : Bool) : BitVec 32 := if load then 0xf860788b else 0xf820788b

def mode : AddrMode := .RegOffset (.gpr 4) (.gpr 0) .UXTX 3

def action (load : Bool) : Instr :=
  if load then .ldr .W64 .X64 false (.gpr 11) mode else .str .X64 (.gpr 11) mode

theorem raw_decode : ∀ b, decode (raw b) = some (action b) := by decide +kernel

def ea (s : CpuState O V) := s.readReg64 (.gpr 4) + (s.readReg64 (.gpr 0) <<< 3)
def permitted [VmMeta V] (b : Bool) (s : CpuState O V) :=
  if b then s.mem.canRead (ea s) 8 else s.mem.canWrite (ea s) 8

def success [VmMeta V] (b : Bool) (s : CpuState O V) : CpuState O V :=
  (if b then s.writeReg64 (.gpr 11) (s.mem.read64 (ea s))
    else s.setMem (s.mem.write64 (ea s) (s.readReg64 (.gpr 11)))).advancePC

theorem run_action [VmMeta V] (s : CpuState O V) (b : Bool) :
    execInstPure (action b) s = if permitted b s then success b s else s.setStatus (.Exception "permission fault") := by
  cases b <;> unfold action permitted success
  all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | (split <;> rename_i h <;> simp_all [execInstPure,mode,AddrMode.baseReg,checkRegSPAligned,
              checkAddrSPAligned,evalAddrMode,ea,extendVal,MemWidth.bytes,
              Mem.writeSized,Mem.readSized,CpuState.writeReg])

theorem step [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (b : Bool)
    (matched : s.mem.read32 s.pc = raw b) :
    Step p s t ↔ s.status = .Running ∧ t =
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        (if permitted b s then success b s else s.setStatus (.Exception "permission fault"))
      else {s with status:=.Halted} := by
  by_cases run : s.status = .Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc = some (action b) := by
        simp [CpuProgram.fetchMem,good.1,good.2,matched,raw_decode]
      rw [step_of_fetch p s t (action b) run fetch (by cases b <;> simp [action])]
      rw [run_action]
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases aligned : s.pc.toNat % 4 = 0
      · exact Or.inr (Bool.eq_false_iff.mpr (fun perm => good ⟨aligned,perm⟩))
      · exact Or.inl aligned
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

#print axioms raw_decode
#print axioms step
def access (b : Bool) (a : BitVec 64) : Access := if b then .load a 8 else .store a 8

def baseEvent (b : Bool) (a : BitVec 64) : Effect := if b then .memRead a 8 else .memWrite a 8

def packed (m : Mem V) (a : BitVec 64) : BitVec 64 :=
  (m.readBytes a 8).foldr (fun byte acc => (acc <<< 8) ||| byte.zeroExtend 64) 0

theorem packed_eight (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 8) = [packed m a] := by
  simp [packed,Mem.readBytes,packBytesLE]

theorem inst_trace (s t : State) (b : Bool) :
    instEffects s t (action b) = if permitted b s then
      (baseEvent b (ea s)) :: (if s.dit then []
        else [.nonDit [packed (if b then s.mem else t.mem) (ea s)]]) else [] := by
  cases b <;> cases hd : s.dit
  all_goals
    unfold action permitted baseEvent
    simp only [Bool.false_eq_true,↓reduceIte]
    split <;> rename_i h
    all_goals simp_all [instEffects,instEffectsBase,isDitCovered,nonDitDataVals,
      memDataWords,mode,AddrMode.baseReg,checkRegSPAligned,checkAddrSPAligned,
      evalAddrMode,extendVal,ea,MemWidth.bytes,packed_eight]

theorem trace (p : Program) (s t : State) (b : Bool) (matched : s.mem.read32 s.pc = raw b) :
    stepEffects p s t = .pc s.pc ::
      (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ permitted b s=true then
       baseEvent b (ea s) :: (if s.dit then [] else [.nonDit [packed (if b then s.mem else t.mem) (ea s)]])
       else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases a : s.pc.toNat%4=0
  · cases e : s.mem.canExec s.pc 4 <;> cases h : permitted b s <;>
      simp [a,matched,raw_decode,inst_trace,h]
  · simp [a]

#print axioms trace
end HOLBridge.SiteMemory

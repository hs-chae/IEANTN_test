import FamilyAction
import Word32Bus

namespace HOLBridge.RegisterOffset
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (rowWord w32Action zr ready ready_iff bytesAt fetched_bytes)
set_option maxHeartbeats 5000000

def width (wide : Bool) : Nat := if wide then 8 else 4
def shift (wide : Bool) : Nat := if wide then 3 else 2
def offset (wide k : Bool) (s : Arch) (m : BitVec 5) :=
  if k then zr s m <<< shift wide else zr s m
def address (wide k : Bool) (s : Arch) (n m : BitVec 5) :=
  s.regs n + offset wide k s m
def allowed [VmMeta V] (wide b : Bool) (s : CpuState O V) (a : BitVec 64) :=
  if b then s.mem.canRead a (width wide) else s.mem.canWrite a (width wide)
def action (wide b : Bool) (n m t : BitVec 5) (k : Bool) :=
  if wide then FamilyMemory.action b n m t k else w32Action b n m t k
def doneState [VmMeta V] (wide b : Bool) (s : CpuState O V) (a : BitVec 64) (t : BitVec 5) :=
  if wide then FamilyMemory.doneState b s a t
  else (if b then s.writeReg32 (Reg.fromZRBits t) (s.mem.read32 a)
        else s.setMem (s.mem.write32 a (s.readReg32 (Reg.fromZRBits t)))).advancePC

theorem w32Address (s : CpuState O V) (n m : BitVec 5) (k : Bool) :
    evalAddrMode s (.RegOffset (Reg.fromSPBits n) (Reg.fromZRBits m) .UXTX (if k then 2 else 0)) =
      (address false k (dm s) n m,none) := by
  cases k <;> simp [evalAddrMode,address,offset,shift,extendVal,FamilyMemory.base_read,FamilyMemory.zr_read]

theorem execution [VmMeta V] (s : CpuState O V) (wide b : Bool) (n m t : BitVec 5) (k : Bool) :
    execInstPure (action wide b n m t k) s =
      if checkRegSPAligned s (Reg.fromSPBits n) then
        (if allowed wide b s (address wide k (dm s) n m) then doneState wide b s (address wide k (dm s) n m) t
         else s.setStatus (.Exception "permission fault"))
      else s.setStatus (.Exception "SP alignment fault") := by
  cases wide
  · cases b <;> cases h : checkRegSPAligned s (Reg.fromSPBits n) <;>
      simp [action,w32Action,execInstPure,checkAddrSPAligned,AddrMode.baseReg,h,w32Address,
        allowed,width,doneState,MemWidth.bytes,Mem.readSized,Mem.writeSized,CpuState.writeReg,CpuState.readReg32,
        CpuState.writeReg32]
    all_goals first | (split <;> simp_all) | rfl
  · exact FamilyMemory.execution s b n m t k

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s u : CpuState O V)
    (wide b : Bool) (n m t : BitVec 5) (k : BitVec 1) (raw : s.mem.read32 s.pc = rowWord wide b n m t k) :
    Step p s u ↔ s.status=.Running ∧ u =
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        (if checkRegSPAligned s (Reg.fromSPBits n) then
          (if allowed wide b s (address wide (k.getLsbD 0) (dm s) n m) then
            doneState wide b s (address wide (k.getLsbD 0) (dm s) n m) t
           else s.setStatus (.Exception "permission fault"))
         else s.setStatus (.Exception "SP alignment fault"))
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc = some (action wide b n m t (k.getLsbD 0)) := by
        simp [CpuProgram.fetchMem,good.1,good.2,raw,FamilyMemory.row_decode,action]
      rw [step_of_fetch p s u _ run fetch
        (by cases wide <;> cases b <;> simp [action,w32Action,FamilyMemory.action]),execution]
    · rw [ite_eq_right good]
      apply noFetchStep p s u run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

def baseEvent (wide b : Bool) (a : BitVec 64) : Effect :=
  if b then .memRead a (width wide) else .memWrite a (width wide)
def access (wide b : Bool) (a : BitVec 64) : Access :=
  if b then .load a (width wide) else .store a (width wide)
def packed (wide : Bool) (m : Mem V) (a : BitVec 64) : BitVec 64 :=
  (m.readBytes a (width wide)).foldr (fun byte acc => (acc <<< 8) ||| byte.zeroExtend 64) 0

theorem packed_four (m : Mem V) (a : BitVec 64) : packBytesLE (m.readBytes a 4) = [packed false m a] := by
  simp [packed,width,Mem.readBytes,packBytesLE]

theorem inst_trace (s u : State) (wide b : Bool) (n m t : BitVec 5) (k : Bool) :
    instEffects s u (action wide b n m t k) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed wide b s (address wide k (dm s) n m) then
      baseEvent wide b (address wide k (dm s) n m) :: (if s.dit then [] else
        [.nonDit [packed wide (if b then s.mem else u.mem) (address wide k (dm s) n m)]]) else [] := by
  cases wide
  · cases b
    · cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
        cases grant : s.mem.canWrite (address false k (dm s) n m) 4 <;>
        simp [action,w32Action,allowed,width,baseEvent,instEffects,instEffectsBase,isDitCovered,
          nonDitDataVals,memDataWords,checkAddrSPAligned,AddrMode.baseReg,w32Address,
          MemWidth.bytes,packed_four,hd,hr,grant]
    · cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
        cases grant : s.mem.canRead (address false k (dm s) n m) 4 <;>
        simp [action,w32Action,allowed,width,baseEvent,instEffects,instEffectsBase,isDitCovered,
          nonDitDataVals,memDataWords,checkAddrSPAligned,AddrMode.baseReg,w32Address,
          MemWidth.bytes,packed_four,hd,hr,grant]
  · exact FamilyMemory.inst_trace s u b n m t k

theorem fullTrace (p : Program) (s u : State) (wide b : Bool) (n m t : BitVec 5) (k : BitVec 1)
    (raw : s.mem.read32 s.pc=rowWord wide b n m t k) :
    stepEffects p s u = .pc s.pc ::
      (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ checkRegSPAligned s (Reg.fromSPBits n)=true ∧
         allowed wide b s (address wide (k.getLsbD 0) (dm s) n m)=true then
       baseEvent wide b (address wide (k.getLsbD 0) (dm s) n m) :: (if s.dit then [] else
          [.nonDit [packed wide (if b then s.mem else u.mem) (address wide (k.getLsbD 0) (dm s) n m)]]) else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases align : s.pc.toNat%4=0
  · have dec : decode (rowWord wide b n m t k)=some (action wide b n m t (k.getLsbD 0)) := FamilyMemory.row_decode ..
    cases e : s.mem.canExec s.pc 4 <;>
      cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases h : allowed wide b s (address wide (k.getLsbD 0) (dm s) n m) <;>
      simp [align,raw,dec,inst_trace,hr] <;> exact h
  · simp [align]

#print axioms fullStep
#print axioms fullTrace
end HOLBridge.RegisterOffset

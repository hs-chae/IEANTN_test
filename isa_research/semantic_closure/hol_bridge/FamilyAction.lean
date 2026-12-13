import FamilyDecode
import MemorySimulation

namespace HOLBridge.FamilyMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.SiteMemory
set_option maxHeartbeats 5000000

def zr (a : Arch) (i : BitVec 5) := if i=31#5 then 0#64 else a.regs i
def off (a : Arch) (m : BitVec 5) (k : Bool) := if k then zr a m <<< 3 else zr a m
def address (a : Arch) (n m : BitVec 5) (k : Bool) := a.regs n + off a m k
def ready (a : Arch) (n : BitVec 5) : Prop := n=31#5 → (a.regs n).toNat%16=0

theorem base_read (s : CpuState O V) (n : BitVec 5) :
    s.readReg64 (Reg.fromSPBits n) = (dm s).regs n := by
  by_cases h : n=31#5 <;> simp [Reg.fromSPBits,CpuState.readReg64,dm,h]
theorem zr_read (s : CpuState O V) (d : BitVec 5) :
    s.readReg64 (Reg.fromZRBits d) = zr (dm s) d := by
  by_cases h : d=31#5 <;> simp [Reg.fromZRBits,CpuState.readReg64,dm,zr,h]

theorem sp_coordinate (s : CpuState O V) : s.spAligned=true ↔ s.sp.toNat%16=0 := by
  change (s.sp &&& 15#64 == 0#64) = true ↔ _
  rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_and]
  exact (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4)).to_iff

theorem ready_iff (s : CpuState O V) (n : BitVec 5) :
    ready (dm s) n ↔ checkRegSPAligned s (Reg.fromSPBits n)=true := by
  by_cases h : n=31#5
  · subst n
    exact (by simpa [ready,dm,checkRegSPAligned,Reg.fromSPBits] using (sp_coordinate s).symm)
  · simp [ready,checkRegSPAligned,Reg.fromSPBits,h]

def allowed [VmMeta V] (b : Bool) (s : CpuState O V) (a : BitVec 64) :=
  if b then s.mem.canRead a 8 else s.mem.canWrite a 8

def doneState [VmMeta V] (b : Bool) (s : CpuState O V) (a : BitVec 64) (t : BitVec 5) :=
  (if b then s.writeReg64 (Reg.fromZRBits t) (s.mem.read64 a)
   else s.setMem (s.mem.write64 a (s.readReg64 (Reg.fromZRBits t)))).advancePC

theorem actualAddress (s : CpuState O V) (n m : BitVec 5) (k : Bool) :
    evalAddrMode s (.RegOffset (Reg.fromSPBits n) (Reg.fromZRBits m) .UXTX (if k then 3 else 0)) =
      (address (dm s) n m k,none) := by
  cases k <;> simp [evalAddrMode,address,off,extendVal,base_read,zr_read]

theorem execution [VmMeta V] (s : CpuState O V) (b : Bool) (n m t : BitVec 5) (k : Bool) :
    execInstPure (action b n m t k) s =
      if checkRegSPAligned s (Reg.fromSPBits n) then
        (if allowed b s (address (dm s) n m k) then doneState b s (address (dm s) n m k) t
         else s.setStatus (.Exception "permission fault"))
      else s.setStatus (.Exception "SP alignment fault") := by
  cases b <;> cases h : checkRegSPAligned s (Reg.fromSPBits n) <;>
    simp [action,execInstPure,checkAddrSPAligned,AddrMode.baseReg,h,actualAddress,
      allowed,doneState,MemWidth.bytes,Mem.readSized,Mem.writeSized,CpuState.writeReg]
  all_goals first | (split <;> simp_all) | rfl

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s u : CpuState O V)
    (b : Bool) (n m t : BitVec 5) (k : BitVec 1)
    (raw : s.mem.read32 s.pc = word b n m t k) :
    Step p s u ↔ s.status=.Running ∧ u =
      if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
        (if checkRegSPAligned s (Reg.fromSPBits n) then
          (if allowed b s (address (dm s) n m (k.getLsbD 0)) then
            doneState b s (address (dm s) n m (k.getLsbD 0)) t
           else s.setStatus (.Exception "permission fault"))
         else s.setStatus (.Exception "SP alignment fault"))
      else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc = some (action b n m t (k.getLsbD 0)) := by
        simp [CpuProgram.fetchMem,good.1,good.2,raw,decode_all]
      rw [step_of_fetch p s u _ run fetch (by cases b <;> simp [action]),execution]
    · rw [ite_eq_right good]
      apply noFetchStep p s u run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro h
    cases h <;> contradiction

def byte (w : BitVec 32) (i : Nat) := w.extractLsb' (8*i) 8

def bytesAt (a : Arch) (w : BitVec 32) : Prop :=
  a.bytes a.pc=byte w 0 ∧ a.bytes (a.pc+1#64)=byte w 1 ∧
  a.bytes (a.pc+2#64)=byte w 2 ∧ a.bytes (a.pc+3#64)=byte w 3

theorem fetched_bytes (s : CpuState O V) (w : BitVec 32) : s.mem.read32 s.pc=w ↔ bytesAt (dm s) w := by
  have eq : w = byte w 3 ++ byte w 2 ++ byte w 1 ++ byte w 0 := by
    unfold byte
    bv_normalize
  change (s.mem.read8 (s.pc+3#64) ++ s.mem.read8 (s.pc+2#64) ++ s.mem.read8 (s.pc+1#64) ++
    s.mem.read8 (s.pc+0#64) = w) ↔ _
  conv => lhs; rhs; rw [eq]
  simp only [BitVec.add_zero,cat_iff]
  exact ⟨fun ⟨⟨⟨z,y⟩,x⟩,v⟩ => ⟨v,x,y,z⟩,fun ⟨v,x,y,z⟩ => ⟨⟨⟨z,y⟩,x⟩,v⟩⟩

theorem byte_coordinate (w : BitVec 32) (i : Nat) :
    (byte w i).toNat = (w.toNat / 2^(8*i)) % 256 := by simp [byte,Nat.shiftRight_eq_div_pow]

theorem inst_trace (s u : State) (b : Bool) (n m t : BitVec 5) (k : Bool) :
    instEffects s u (action b n m t k) =
    if checkRegSPAligned s (Reg.fromSPBits n) && allowed b s (address (dm s) n m k) then
      SiteMemory.baseEvent b (address (dm s) n m k) :: (if s.dit then [] else
        [.nonDit [SiteMemory.packed (if b then s.mem else u.mem) (address (dm s) n m k)]]) else [] := by
  cases b
  · cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases grant : s.mem.canWrite (address (dm s) n m k) 8 <;>
      simp [action,allowed,SiteMemory.baseEvent,instEffects,instEffectsBase,isDitCovered,
        nonDitDataVals,memDataWords,checkAddrSPAligned,AddrMode.baseReg,actualAddress,
        MemWidth.bytes,SiteMemory.packed_eight,hd,hr,grant]
  · cases hd : s.dit <;> cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases grant : s.mem.canRead (address (dm s) n m k) 8 <;>
      simp [action,allowed,SiteMemory.baseEvent,instEffects,instEffectsBase,isDitCovered,
        nonDitDataVals,memDataWords,checkAddrSPAligned,AddrMode.baseReg,actualAddress,
        MemWidth.bytes,SiteMemory.packed_eight,hd,hr,grant]

theorem fullTrace (p : Program) (s u : State) (b : Bool) (n m t : BitVec 5) (k : BitVec 1)
    (raw : s.mem.read32 s.pc=word b n m t k) :
    stepEffects p s u = .pc s.pc ::
      (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ checkRegSPAligned s (Reg.fromSPBits n)=true ∧
         allowed b s (address (dm s) n m (k.getLsbD 0))=true then
       SiteMemory.baseEvent b (address (dm s) n m (k.getLsbD 0)) :: (if s.dit then [] else
          [.nonDit [SiteMemory.packed (if b then s.mem else u.mem) (address (dm s) n m (k.getLsbD 0))]]) else []) := by
  unfold stepEffects CpuProgram.fetchMem
  by_cases align : s.pc.toNat%4=0
  · cases e : s.mem.canExec s.pc 4 <;>
      cases hr : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases h : allowed b s (address (dm s) n m (k.getLsbD 0)) <;>
      simp [align,raw,decode_all,inst_trace,hr] <;> exact h
  · simp [align]

#print axioms fullTrace
#print axioms fetched_bytes
#print axioms ready_iff
#print axioms fullStep
end HOLBridge.FamilyMemory

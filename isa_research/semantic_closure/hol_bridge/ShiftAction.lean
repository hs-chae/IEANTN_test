import Division
import ShiftBits

namespace HOLBridge.VariableShift
open Arm64 HOLBridge.DeepMind HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt fetched_bytes)

def code (k : BitVec 2) := 2#4 ++ k
def word (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) := Division.word wide (code k) n m d
def kind (k : BitVec 2) : ShiftType :=
  if k=0 then .LSL else if k=1 then .LSR else if k=2 then .ASR else .ROR
def op (k : BitVec 2) : DataProc2Op :=
  if k=0 then .LSLV else if k=1 then .LSRV else if k=2 then .ASRV else .RORV

def action (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) : Instr :=
  .dataProc2 (RegWidth.ofBool wide) (op k) (Reg.fromZRBits d) (Reg.fromZRBits n) (Reg.fromZRBits m)

theorem fixed (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    word wide k n m d &&& 0x7fe0f000#32=0x1ac02000#32 := by
  change ((_ ++ m ++ (2#4 ++ k) ++ n ++ d) &&& (0x3ff#11 ++ 0#5 ++ (15#4 ++ 0#2) ++ 0#5 ++ 0#5)) =
    0xd6#11 ++ 0#5 ++ (2#4 ++ 0#2) ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,
    @BitVec.and_append 11 5,@BitVec.and_append 4 2,BitVec.and_zero]
  cases wide <;> rfl

theorem raw_complete (w : BitVec 32) : w &&& 0x7fe0f000#32=0x1ac02000#32 ↔
    w=word (w.getLsbD 31) ((Division.code w).extractLsb' 0 2) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) := by
  constructor
  · intro mask
    have coarse := FamilyMemory.acceptMask w 0x7fe0f000#32 0x1ac02000#32 0x7fe00000#32 0x1ac00000#32
      mask (by decide) (by decide)
    have small := congrArg (fun v : BitVec 32 => v.extractLsb' 10 6) mask
    change (w &&& 0x7fe0f000#32).extractLsb' 10 6=(0x1ac02000#32).extractLsb' 10 6 at small
    rw [BitVec.extractLsb'_and,show (0x7fe0f000#32).extractLsb' 10 6=60#6 by decide,
      show (0x1ac02000#32).extractLsb' 10 6=8#6 by decide] at small
    have finite : ∀ v : BitVec 6, v &&& 60#6=8#6 → v=code (v.extractLsb' 0 2) := by
      unfold code
      decide +kernel
    have reconstruct := (Division.raw_complete w).mp (beq_iff_eq.mp coarse)
    exact reconstruct.trans (congrArg (fun v => Division.word (w.getLsbD 31) v
      (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5)) (finite _ small))
  · intro eq
    exact (congrArg (· &&& 0x7fe0f000#32) eq).trans (fixed ..)

theorem raw_fields (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    (word wide k n m d).getLsbD 31=wide ∧ (Division.code (word wide k n m d)).extractLsb' 0 2=k ∧
    (word wide k n m d).extractLsb' 5 5=n ∧ (word wide k n m d).extractLsb' 16 5=m ∧
    (word wide k n m d).extractLsb' 0 5=d := by
  obtain ⟨sf,c,rn,rm,rd⟩ := Division.raw_fields wide (code k) n m d
  exact ⟨sf,(congrArg (fun a : BitVec 6 => a.extractLsb' 0 2) c).trans BitVec.extractLsb'_append_eq_right,rn,rm,rd⟩

theorem raw_decode (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    decode (word wide k n m d)=some (action wide k n m d) := by
  let w := word wide k n m d
  have crc := FamilyMemory.rejectMask w 0x7fe0f000#32 0x1ac02000#32 0x7fe0e000#32 0x1ac04000#32
    (fixed ..) (by decide)
  have decode := Division.decode_row w (Division.fixed ..) (fun eq => Bool.noConfusion (crc.symm.trans (beq_iff_eq.mpr eq)))
  obtain ⟨sf,c,rn,rm,rd⟩ := Division.raw_fields wide (code k) n m d
  have operation : ∀ k : BitVec 2, Division.operation (code k).toNat=some (op k) := by
    unfold Division.operation code op
    decide +kernel
  change Arm64.decode w=_
  rw [decode]
  change (Division.operation (Division.code (Division.word wide (code k) n m d)).toNat).map
    (Division.make (Division.word wide (code k) n m d))=_
  simp only [c,operation,Option.map_some,Division.make,Division.rd,Division.rn,Division.rm,Division.width,sf,rn,rm,rd]
  rfl

private theorem cases_k (k : BitVec 2) : k=0#2 ∨ k=1#2 ∨ k=2#2 ∨ k=3#2 := by decide +revert

def doneState (s : CpuState O V) (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :=
  (if wide then s.writeReg64 (Reg.fromZRBits d)
      (shifted (kind k) (s.readReg64 (Reg.fromZRBits n)) (s.readReg64 (Reg.fromZRBits m)))
   else s.writeReg32 (Reg.fromZRBits d)
      (shifted (kind k) (s.readReg32 (Reg.fromZRBits n)) (s.readReg32 (Reg.fromZRBits m)))).advancePC

private theorem low32_right (x : BitVec 32) (a : Nat) :
    (((x.setWidth 64 >>> a).setWidth 32).setWidth 64) = x.setWidth 64 >>> a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide : 32≤64),BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,BitVec.toNat_setWidth_of_le (by decide : 32≤64)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)

theorem execution [VmMeta V] (s : CpuState O V) (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    execInstPure (action wide k n m d) s=doneState s wide k n m d := by
  rcases cases_k k with rfl|rfl|rfl|rfl <;> cases wide <;>
    simp [action,op,kind,RegWidth.ofBool,execInstPure,execDataProc2,doneState,CpuState.readReg,
      CpuState.writeReg,CpuState.writeReg32,shift32,shift64,shifted]
  rw [low32_right]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (wide : Bool)
    (k : BitVec 2) (n m d : BitVec 5) (bytes : bytesAt (dm s) (word wide k n m d)) :
    Step p s t ↔ s.status=.Running ∧
      t=if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then doneState s wide k n m d else {s with status:=.Halted} := by
  by_cases run : s.status=.Running
  · simp only [run,true_and]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=some (action wide k n m d) := by
        simp [CpuProgram.fetchMem,good.1,good.2,(fetched_bytes ..).mpr bytes,raw_decode]
      exact (step_of_fetch p s t _ run fetch (by simp [action])).trans (congrArg (t=·) (execution ..)).to_iff
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases a : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun h => good ⟨a,h⟩)
      · exact Or.inl a
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem inst_trace (s t : State) (wide : Bool) (k : BitVec 2) (n m d : BitVec 5) :
    instEffects s t (action wide k n m d)=
      if s.dit then [] else [.nonDit [s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits n),
                                    s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits m)]] := by
  rcases cases_k k with rfl|rfl|rfl|rfl <;> cases h : s.dit <;>
    simp [action,op,instEffects,instEffectsBase,nonDitDataVals,isDitCovered,h]

theorem fullTrace (p : Program) (s t : State) (wide : Bool) (k : BitVec 2) (n m d : BitVec 5)
    (bytes : bytesAt (dm s) (word wide k n m d)) :
    stepEffects p s t = .pc s.pc ::
      (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.dit=false then
        [.nonDit [s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits n),s.readReg (RegWidth.ofBool wide) (Reg.fromZRBits m)]] else []) := by
  by_cases align : s.pc.toNat%4=0
  · cases e : s.mem.canExec s.pc 4 <;> cases dit : s.dit <;>
      simp [stepEffects,CpuProgram.fetchMem,align,e,(fetched_bytes ..).mpr bytes,raw_decode,inst_trace,dit]
  · simp [stepEffects,CpuProgram.fetchMem,align]

#print axioms raw_complete
#print axioms raw_decode
#print axioms fullStep
#print axioms fullTrace
end HOLBridge.VariableShift

import StructureDecode
import RegisterGridAction

namespace HOLBridge.StructureMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
set_option maxHeartbeats 2000000

/-- Only these two instruction constructors can reach the execution and leakage functions. -/
theorem decoded (r : BitVec 32) (i : Instr) (h : actual r=some i) :
    (∃ ld q sz k n wb m d, i=.simdLdSt1Multi ld q sz k n wb m d) ∨
    (∃ ld q sz k n wb m d, i=.simdLdStMulti ld q sz k n wb m d) := by
  dsimp [actual,action] at h
  repeat' split at h
  all_goals first
    | cases h; exact Or.inl ⟨_,_,_,_,_,_,_,_,rfl⟩
    | cases h; exact Or.inr ⟨_,_,_,_,_,_,_,_,rfl⟩
    | contradiction

abbrev enabled [VmMeta V] (s : CpuState O V) := s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true

theorem fetch [VmMeta V] (r : BitVec 32) (p : CpuProgram O V) (s : CpuState O V) (h : domain r)
    (raw : s.mem.read32 s.pc=r) : p.fetchMem s.mem s.pc=if enabled s then actual r else none := by
  by_cases pc : s.pc.toNat%4=0 <;> rcases Bool.eq_false_or_eq_true (s.mem.canExec s.pc 4) with ex|ex <;>
    simp [CpuProgram.fetchMem,enabled,pc,ex,raw,decode_row r h]

def run [VmMeta V] (r : BitVec 32) (s : CpuState O V) : CpuState O V :=
  if enabled s then match actual r with | some inst => execInstPure inst s | none => {s with status:=.Halted}
  else {s with status:=.Halted}

private theorem unhandled [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (running : s.status=.Running)
    (empty : p.fetchMem s.mem s.pc=none) : Step p s t ↔ t={s with status:=.Halted} := by
  constructor
  · intro st
    cases st with
    | exec _ h _ => simp [empty] at h
    | exec_svc _ h _ => simp [empty] at h
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped running empty

theorem fullStep [VmMeta V] (r : BitVec 32) (p : CpuProgram O V) (s t : CpuState O V)
    (h : domain r) (raw : s.mem.read32 s.pc=r) : Step p s t ↔ s.status=.Running ∧ t=run r s := by
  have fetched := fetch r p s h raw
  by_cases running : s.status=.Running
  · rw [and_iff_right running]
    unfold run
    by_cases en : enabled s
    · rw [ite_eq_left en] at fetched ⊢
      cases tag : actual r with
      | none => exact unhandled p s t running (fetched.trans tag)
      | some i =>
        have pure : i≠.system false 0#16 := by
          obtain ⟨_,_,_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,_,_,_,_,rfl⟩ := decoded r i tag <;> intro e <;> cases e
        exact step_of_fetch p s t i running (fetched.trans tag) pure
    · rw [ite_eq_right en] at fetched ⊢
      exact unhandled p s t running fetched
  · simp only [running,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem fullTrace (r : BitVec 32) (p : Program) (s u : Arm64.State) (h : domain r) (raw : s.mem.read32 s.pc=r) :
    stepEffects p s u=.pc s.pc :: (if enabled s then (actual r).elim [] (instEffects s u) else []) := by
  unfold stepEffects
  rw [fetch r p s h raw]
  by_cases yes : enabled s
  · rw [ite_eq_left yes,ite_eq_left yes]
    cases actual r <;> rfl
  · rw [ite_eq_right yes,ite_eq_right yes]

def finish (s t : CpuState O V) (n : Reg) (wb : Bool) (m : BitVec 5) (total : Nat) :=
  if wb then (t.writeReg64 n (s.readReg64 n + if m==31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits m))).advancePC
  else t.advancePC

theorem contiguous [VmMeta V] (s : CpuState O V) (ld q : Bool) (sz : BitVec 2) (k : Nat) (n : Reg)
    (wb : Bool) (m d : BitVec 5) :
    let width := SimdMemSize.ofQ q
    let total := k*width.bytes
    let a := s.readReg64 n
    execInstPure (.simdLdSt1Multi ld q sz k n wb m d) s=
    if checkRegSPAligned s n then
      if (if ld then s.mem.canRead a total else s.mem.canWrite a total) then
        finish s (if ld then simdLoadRegs width s.mem k d a s
          else s.setMem (simdStoreRegs width s.readVReg128 k d a s.mem)) n wb m total
      else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault") := by
  cases ld <;> cases sp : checkRegSPAligned s n <;>
    simp only [execInstPure,finish,sp,Bool.not_false,Bool.not_true,↓reduceIte,Bool.false_eq_true]
  all_goals split <;> simp_all

def transferEvent (ld : Bool) (a : BitVec 64) (count : Nat) : Effect := if ld then .memRead a count else .memWrite a count

def transferTrace (legal ld q : Bool) (count : Nat) (n : Reg) (s u : Arm64.State) : List Effect :=
  let a := s.readReg64 n
  let bytes := count*(SimdMemSize.ofQ q).bytes
  let ev := if legal && checkRegSPAligned s n && (if ld then s.mem.canRead a bytes else s.mem.canWrite a bytes)
    then [transferEvent ld a bytes] else []
  if s.dit then ev else match memDataWords s u ev with | [] => ev | vals => ev++[.nonDit vals]

theorem contiguous_trace (s u : Arm64.State) (ld q : Bool) (sz : BitVec 2) (k : Nat) (n : Reg)
    (wb : Bool) (m d : BitVec 5) : instEffects s u (.simdLdSt1Multi ld q sz k n wb m d)=transferTrace true ld q k n s u := by
  cases ld <;> cases sp : checkRegSPAligned s n <;> cases hdit : s.dit <;>
    simp [instEffects,instEffectsBase,isDitCovered,nonDitDataVals,transferTrace,transferEvent,sp,hdit] <;>
    split <;> simp_all

theorem interleaved_trace (s u : Arm64.State) (ld q : Bool) (sz : BitVec 2) (k : Nat) (n : Reg)
    (wb : Bool) (m d : BitVec 5) : instEffects s u (.simdLdStMulti ld q sz k n wb m d)=
      transferTrace (!(sz==3#2 && !q) && (k==2 || k==3 || k==4)) ld q k n s u := by
  cases ld <;> cases sp : checkRegSPAligned s n <;> cases dit : s.dit <;>
    cases bad : (sz==3#2 && !q) <;> cases yes : (k==2 || k==3 || k==4) <;>
    simp only [instEffects,instEffectsBase,isDitCovered,nonDitDataVals,transferTrace,transferEvent,sp,dit,bad,yes,
      Bool.not_true,Bool.not_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.true_and,
      Bool.false_and,Bool.and_false,Bool.false_eq_true,↓reduceIte] <;>
    first | rfl | split <;> simp_all

#print axioms decoded
#print axioms fetch
#print axioms fullStep
#print axioms fullTrace
#print axioms contiguous
#print axioms contiguous_trace
#print axioms interleaved_trace
end HOLBridge.StructureMemory

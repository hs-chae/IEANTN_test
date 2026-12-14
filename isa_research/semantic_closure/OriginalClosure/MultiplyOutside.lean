import MultiplySimulation
import Division

namespace OriginalClosure.MultiplyOutside
open Arm64 HOLBridge HOLBridge.StatePorts
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def outside (w : BitVec 32) :=
  w &&& 0x7f000000#32=0x1b000000#32 ∧ w &&& 0x7fe00000#32 ≠ 0x1b000000#32 ∧
  w &&& 0xffe00000#32 ≠ 0x9ba00000#32 ∧ w &&& 0xffe0fc00#32 ≠ 0x9bc07c00#32 ∧
  w &&& 0xffe0fc00#32 ≠ 0x9b407c00#32

def assemble (sf : BitVec 1) (group : BitVec 7) (op : BitVec 3) (m : BitVec 5)
    (sub : BitVec 1) (a n d : BitVec 5) : BitVec 32 := sf ++ group ++ op ++ m ++ sub ++ a ++ n ++ d

theorem reconstruct (w : BitVec 32) : assemble (w.extractLsb' 31 1) (w.extractLsb' 24 7)
    (w.extractLsb' 21 3) (w.extractLsb' 16 5) (w.extractLsb' 15 1) (w.extractLsb' 10 5)
    (w.extractLsb' 5 5) (w.extractLsb' 0 5) = w := by
  unfold assemble
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 31=24+7),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24=21+3),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 21=16+5),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16=15+1),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 15=10+5),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 10=5+5),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 5=0+5)]
  exact BitVec.extractLsb'_eq_self

theorem mask_components (sf : BitVec 1) (group : BitVec 7) (op : BitVec 3) (m : BitVec 5)
    (sub : BitVec 1) (a n d : BitVec 5) (ms : BitVec 1) (mg : BitVec 7) (mo : BitVec 3)
    (mu : BitVec 1) (ma : BitVec 5) :
    assemble sf group op m sub a n d &&& assemble ms mg mo 0 mu ma 0 0 =
    assemble (sf &&& ms) (group &&& mg) (op &&& mo) 0 (sub &&& mu) (a &&& ma) 0 0 := by
  have z (v : BitVec 5) : v &&& (0:BitVec 5)=0 := BitVec.and_zero
  simp only [assemble,@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 17 5,
    @BitVec.and_append 16 1,@BitVec.and_append 11 5,@BitVec.and_append 8 3,@BitVec.and_append 1 7,z]

def fieldsOutside (sf : BitVec 1) (op : BitVec 3) (sub : BitVec 1) (a : BitVec 5) : Prop :=
  op≠0 ∧ ¬(sf=1 ∧ op=5) ∧ ¬(sf=1 ∧ (op=2 ∨ op=6) ∧ sub=0 ∧ a=31)

theorem classify (sf : BitVec 1) (op : BitVec 3) (m : BitVec 5) (sub : BitVec 1) (a n d : BitVec 5) :
    outside (assemble sf 27 op m sub a n d) ↔ fieldsOutside sf op sub a := by
  unfold outside
  rw [show 0x7f000000#32=assemble 0 127 0 0 0 0 0 0 by decide,
      show 0x7fe00000#32=assemble 0 127 7 0 0 0 0 0 by decide,
      show 0xffe00000#32=assemble 1 127 7 0 0 0 0 0 by decide,
      show 0xffe0fc00#32=assemble 1 127 7 0 1 31 0 0 by decide]
  simp only [mask_components]
  unfold fieldsOutside
  revert sf op sub a
  decide +kernel

theorem raw_parts (w : BitVec 32) (h : w &&& 0x7f000000#32=0x1b000000#32) :
    w=assemble (w.extractLsb' 31 1) 27 (w.extractLsb' 21 3) (w.extractLsb' 16 5)
      (w.extractLsb' 15 1) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5) := by
  have group := congrArg (fun b : BitVec 32 => b.extractLsb' 24 7) h
  rw [BitVec.extractLsb'_and,show (0x7f000000#32).extractLsb' 24 7=BitVec.allOnes 7 by decide,
    BitVec.and_allOnes] at group
  rw [←show w.extractLsb' 24 7=27 from group]
  exact (reconstruct w).symm

def active (w : BitVec 32) := w.getLsbD 31 && ((w.extractLsb' 21 3).toNat==1)

def instruction (w : BitVec 32) : Instr := .dataProc3 .W64
  (if w.getLsbD 15 then .SMSUBL else .SMADDL)
  (Reg.fromZRBits (w.extractLsb' 0 5)) (Reg.fromZRBits (w.extractLsb' 5 5))
  (Reg.fromZRBits (w.extractLsb' 16 5)) (Reg.fromZRBits (w.extractLsb' 10 5))

private theorem bits (w : BitVec 32) (i : Nat) : (w.extractLsb' i 1).getLsbD 0=w.getLsbD i := by
  simp [BitVec.getLsbD_extractLsb']

theorem decode_outside (w : BitVec 32) (h : outside w) :
    decode w=if active w then some (instruction w) else none := by
  let sf:=w.extractLsb' 31 1
  let k:=w.extractLsb' 21 3
  let u:=w.extractLsb' 15 1
  let a:=w.extractLsb' 10 5
  have permitted : fieldsOutside sf k u a :=
    (classify ..).mp ((raw_parts w h.1) ▸ h)
  have finite : ∀ (s : BitVec 1) (o : BitVec 3) (b : BitVec 1) (r : BitVec 5), fieldsOutside s o b r →
      o.toNat≠0 ∧ (s.getLsbD 0=true → o.toNat≠5) ∧
      (s.getLsbD 0=true → (o.toNat=2 ∨ o.toNat=6) → b.getLsbD 0=false → r≠31) := by
    unfold fieldsOutside; decide +kernel
  obtain ⟨noAcc,noLong,noHigh⟩ := finite sf k u a permitted
  dsimp only [sf,k,u,a] at noAcc noLong noHigh
  rw [bits] at noLong noHigh
  rw [bits] at noHigh
  rw [Multiply.decode_row w h.1]
  unfold Multiply.extract active instruction
  clear h permitted finite
  have bound : (w.extractLsb' 21 3).toNat < 8 := (w.extractLsb' 21 3).isLt
  have casesOp : (w.extractLsb' 21 3).toNat=0 ∨ (w.extractLsb' 21 3).toNat=1 ∨ (w.extractLsb' 21 3).toNat=2 ∨ (w.extractLsb' 21 3).toNat=3 ∨ (w.extractLsb' 21 3).toNat=4 ∨ (w.extractLsb' 21 3).toNat=5 ∨ (w.extractLsb' 21 3).toNat=6 ∨ (w.extractLsb' 21 3).toNat=7 := by omega
  rcases casesOp with k|k|k|k|k|k|k|k <;> cases hs : w.getLsbD 31 <;> cases hu : w.getLsbD 15 <;>
    simp [k,hs,hu] at noAcc noLong noHigh ⊢ <;> first | contradiction | exact noHigh hu


theorem raw_counts :
    let keys := (List.range 1024).map fun z =>
      (BitVec.ofNat 1 (z/512),BitVec.ofNat 3 (z/64),BitVec.ofNat 1 (z/32),BitVec.ofNat 5 z)
    let complement := keys.filter fun (s,k,u,a) => decide (k≠0 ∧ ¬(s=1 ∧ k=5) ∧ ¬(s=1 ∧ (k=2 ∨ k=6) ∧ u=0 ∧ a=31))
    let signed := complement.filter fun (s,k,_,_) => s==1 && k==1
    complement.length*32^3=27197440 ∧ signed.length*32^3=2097152 ∧
      (complement.length-signed.length)*32^3=25100288 := by decide +kernel

def gpr (w : BitVec 32) (k : Nat) := Reg.fromZRBits (w.extractLsb' k 5)

def integer (sub : Bool) (x y : BitVec 32) (a : BitVec 64) : Int :=
  if sub then (a.toNat:Int) - x.toInt*y.toInt else (a.toNat:Int) + x.toInt*y.toInt

theorem word_value (sub : Bool) (x y : BitVec 32) (a : BitVec 64) :
    BitVec.ofInt 64 (integer sub x y a) =
    if sub then a-x.signExtend 64*y.signExtend 64 else a+x.signExtend 64*y.signExtend 64 := by
  have same : BitVec.ofInt 64 (a.toNat:Int)=a := by simp
  cases sub <;> simp only [integer,↓reduceIte,Bool.false_eq_true,Int.sub_eq_add_neg,BitVec.sub_eq_add_neg,
    BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul,BitVec.signExtend,same]

def result (s : CpuState O V) (w : BitVec 32) :=
  (s.writeReg64 (gpr w 0) (BitVec.ofInt 64 (integer (w.getLsbD 15)
    (s.readReg32 (gpr w 5)) (s.readReg32 (gpr w 16)) (s.readReg64 (gpr w 10))))).advancePC

theorem execution [VmMeta V] (s : CpuState O V) (w : BitVec 32) :
    execInstPure (instruction w) s = result s w := by
  cases hu : w.getLsbD 15 <;> simp only [instruction,hu,↓reduceIte,Bool.false_eq_true,
    execInstPure,execDataProc3,CpuState.writeReg,result,word_value,gpr]

def outcome (s : CpuState O V) (w : BitVec 32) :=
  if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ active w=true
  then result s w else {s with status := .Halted}

theorem fetch (p : CpuProgram O V) (s : CpuState O V) (w : BitVec 32) (h : outside w)
    (bytes : FamilyMemory.bytesAt (dm s) w) : p.fetchMem s.mem s.pc =
    if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ active w=true then some (instruction w) else none := by
  by_cases al : s.pc.toNat%4=0 <;> cases ex : s.mem.canExec s.pc 4 <;> cases act : active w <;>
    simp [CpuProgram.fetchMem,al,ex,act,(FamilyMemory.fetched_bytes ..).mpr bytes,decode_outside w h]

theorem fullStep [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) (w : BitVec 32)
    (h : outside w) (bytes : FamilyMemory.bytesAt (dm s) w) :
    Step p s t ↔ s.status=.Running ∧ t=outcome s w := by
  have f := fetch p s w h bytes
  by_cases run : s.status=.Running
  · simp only [run,true_and,outcome]
    split
    · rename_i guard
      rw [ite_eq_left guard] at f
      exact (DeepMind.step_of_fetch p s t _ run f (by unfold instruction; simp)).trans
        ((congrArg (t=·) (execution s w)).to_iff)
    · rename_i guard
      rw [ite_eq_right guard] at f
      constructor
      · intro step
        cases step with
        | exec _ ff _ => rw [f] at ff; contradiction
        | exec_svc _ ff _ => rw [f] at ff; contradiction
        | halt_unmapped => rfl
      · rintro rfl; exact .halt_unmapped run f
  · simp only [run,false_and,iff_false]
    intro step; cases step <;> contradiction

def leak (s : Arm64.State) (w : BitVec 32) :=
  [s.readReg .W32 (gpr w 5),s.readReg .W32 (gpr w 16),s.readReg64 (gpr w 10)]

theorem instruction_effects (s t : Arm64.State) (w : BitVec 32) :
    instEffects s t (instruction w)=if s.dit then [] else [.nonDit (leak s w)] := by
  unfold instruction
  cases hu : w.getLsbD 15 <;> cases d : s.dit <;>
    simp [d,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,leak,gpr]

theorem fullTrace (p : Program) (s t : Arm64.State) (w : BitVec 32) (h : outside w)
    (bytes : FamilyMemory.bytesAt (dm s) w) : stepEffects p s t =
    .pc s.pc :: (if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ active w=true ∧ s.dit=false
      then [.nonDit (leak s w)] else []) := by
  rw [stepEffects,fetch p s w h bytes]
  by_cases al : s.pc.toNat%4=0 <;> cases ex : s.mem.canExec s.pc 4 <;> cases act : active w <;>
    cases d : s.dit <;> simp [al,ex,act,d,instruction_effects]

/-- Original s2n has no successor on this complement. The Linux machine has
    a successor precisely when it is running, including for unallocated words. -/
theorem empty_iff [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) (w : BitVec 32)
    (h : outside w) (bytes : FamilyMemory.bytesAt (dm s) w) :
    (∀ t, ¬Step p s t) ↔ s.status≠.Running := by
  constructor
  · intro e run; exact e _ ((fullStep p s _ w h bytes).mpr ⟨run,rfl⟩)
  · intro nr t step; exact nr ((fullStep p s t w h bytes).mp step).1

end OriginalClosure.MultiplyOutside

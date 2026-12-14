import WritebackOutsideTerms
import WritebackOutsideDecode
import WritebackAction
import MemoryOutsideComparison

namespace HOLBridge.Physical.WBOutside
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.WritebackOutside (word action domain)
open HOLBridge.Writeback (address separate mode newBase)
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)

theorem guard_iff (w : BitVec 32) (R : State → State → Prop) (s t : State) :
    interpret outsideWBGuard R w s t ↔ domain w ∧ bytesAt s.arch w := by
  change (_ ∧ MulFamily.byteGuard s.arch w) ↔ _
  rw [MulFamily.byteGuard_iff]
  rfl

def noSource (_ _ : State) : Prop := False

theorem exact_original (R : State → State → Prop) : interpret outsideWB R ↔
    ∀ w s t, domain w ∧ bytesAt s.arch w → ¬R s t := by
  rw [outsideWB_structure]
  constructor
  · intro law w s t img st
    exact (law w s t ((guard_iff ..).mpr img)).mp st
  · intro law w s t img
    exact ⟨law w s t ((guard_iff ..).mp img),fun f => False.elim f⟩

theorem source_checked : interpret outsideWB noSource :=
  (exact_original _).mpr (fun _ _ _ _ h => h)

set_option maxHeartbeats 3000000

def success (pre : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O Meta) :=
  ((s.writeReg64 (Reg.fromSPBits n) (newBase (dm s) n i)).writeReg64 (Reg.fromZRBits d)
      ((s.mem.read32 (address pre (dm s) n i)).signExtend 64)).advancePC

def linuxResult [VmMeta Meta] (pre wide b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O Meta) :=
  if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d ∧ wide=false ∧ b=false then
    if checkRegSPAligned s (Reg.fromSPBits n) then
      if s.mem.canRead (address pre (dm s) n i) 4 then success pre n i d s
      else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault")
  else {s with status:=.Halted}

private theorem execute [VmMeta Meta] (pre : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s : CpuState O Meta) :
  execInstPure (action pre n i d) s =
    if checkRegSPAligned s (Reg.fromSPBits n) then
      if s.mem.canRead (address pre (dm s) n i) 4 then success pre n i d s else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault") := by
  cases pre <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n) <;>
    simp [action,mode,execInstPure,checkAddrSPAligned,AddrMode.baseReg,evalAddrMode,FamilyMemory.base_read,
      address,newBase,success,MemWidth.bytes,Mem.readSized,CpuState.writeReg,sp] <;> split <;> simp_all

private theorem failed [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta)
    (run : s.status=.Running) (fetch : p.fetchMem s.mem s.pc=none) : Step p s t ↔ t={s with status:=.Halted} := by
  constructor
  · intro st
    cases st with
    | exec _ someInst _ => simp [fetch] at someInst
    | exec_svc _ someInst _ => simp [fetch] at someInst
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (pre wide b : Bool)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (img : bytesAt (dm s) (word pre wide b n i d)) :
    Step p s t ↔ s.status=.Running ∧ t=linuxResult pre wide b n i d s := by
  have raw := (fetched_bytes ..).mpr img
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    unfold linuxResult
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ separate n d ∧ wide=false ∧ b=false
    · rw [ite_eq_left good]
      have f : p.fetchMem s.mem s.pc=some (action pre n i d) := by
        rw [CpuProgram.fetchMem]
        simp only [good.1,good.2.1,raw,WritebackOutside.decode_word,ite_eq_left good.2.2]
        rfl
      rw [step_of_fetch p s t _ run f (by simp [action]),execute]
    · rw [ite_eq_right good]
      apply failed p s t run
      by_cases align : s.pc.toNat%4=0
      · cases ex : s.mem.canExec s.pc 4
        · simp [CpuProgram.fetchMem,align,ex]
        · have bad : ¬(separate n d ∧ wide=false ∧ b=false) := fun ok => good ⟨align,ex,ok⟩
          simp [CpuProgram.fetchMem,align,ex,raw,WritebackOutside.decode_word,bad]
      · simp [CpuProgram.fetchMem,align]
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem original_comparison_iff [VmMeta Meta] (R : State → State → Prop) (proof : interpret outsideWB R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (pre wide reserved : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (img : bytesAt s.arch (word pre wide reserved n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    y.status≠.Running := by
  have stuck (t : State) := (exact_original R).mp proof _ s t ⟨WritebackOutside.fixed ..,img⟩
  have step (u : CpuState O Meta) := fullStep p y u pre wide reserved n i d (rel ▸ img)
  constructor
  · intro bi run
    obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck t nt
  · intro stop
    exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩


theorem fullTrace (p : Program) (s u : Arm64.State) (pre wide b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (img : bytesAt (dm s) (word pre wide b n i d)) :
    let a := address pre (dm s) n i
    stepEffects p s u=.pc s.pc::(if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧
      (separate n d ∧ wide=false ∧ b=false) ∧ checkRegSPAligned s (Reg.fromSPBits n)=true ∧ s.mem.canRead a 4=true then
      [.memRead a 4] ++ (if s.dit then [] else [.nonDit [RegisterOffset.packed false s.mem a]]) else []) := by
  have raw := (fetched_bytes ..).mpr img
  dsimp only
  unfold stepEffects CpuProgram.fetchMem
  by_cases align : s.pc.toNat%4=0
  · cases ex : s.mem.canExec s.pc 4
    · simp [align]
    · by_cases ok : separate n d ∧ wide=false ∧ b=false
      · simp only [align,raw,WritebackOutside.decode_word,ite_eq_left ok,true_and]
        cases data : s.mem.canRead (address pre (dm s) n i) 4 <;> cases pre <;> cases hd : s.dit <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n) <;>
          simp [address] at data
        all_goals simp [action,mode,instEffects,instEffectsBase,isDitCovered,nonDitDataVals,memDataWords,
            MemWidth.bytes,RegisterOffset.packed_four,checkAddrSPAligned,AddrMode.baseReg,evalAddrMode,
            address,FamilyMemory.base_read,hd,sp,ok.2.1,ok.2.2,data] <;> exact ok.1
      · simp [align,raw,WritebackOutside.decode_word,ok]
  · simp [align]

#print axioms fullStep
#print axioms fullTrace
#print axioms original_comparison_iff
end HOLBridge.Physical.WBOutside

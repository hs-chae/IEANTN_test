import MemoryOutsideTerms
import MemoryOutsideDecode
import NarrowMemoryComparison

namespace HOLBridge.Physical.MemOutside
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.MemoryOutside (word op)
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)

theorem guard_iff (w : BitVec 32) (R : State → State → Prop) (s t : State) :
    interpret outsideMemGuard R w s t ↔ w &&& 0xbf800000#32=0xb9800000#32 ∧ bytesAt s.arch w := by
  change (_ ∧ MulFamily.byteGuard s.arch w) ↔ _
  rw [MulFamily.byteGuard_iff]
  rfl

def noSource (_ _ : State) : Prop := False

theorem exact_original (R : State → State → Prop) : interpret outsideMem R ↔
    ∀ w s t, w &&& 0xbf800000#32=0xb9800000#32 ∧ bytesAt s.arch w → ¬R s t := by
  rw [outsideMem_structure]
  constructor
  · intro law w s t img st
    exact (law w s t ((guard_iff ..).mpr img)).mp st
  · intro law w s t img
    exact ⟨law w s t ((guard_iff ..).mp img),fun f => False.elim f⟩

theorem source_checked : interpret outsideMem noSource :=
  (exact_original _).mpr (fun _ _ _ _ h => h)

private def addr (wide : Bool) (n : BitVec 5) (i : BitVec 12) (s : CpuState O Meta) :=
  (dm s).regs n + ImmediateMemory.offset wide i

def linuxResult [VmMeta Meta] (wide reserved : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (s : CpuState O Meta) :=
  if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
    if reserved then {s with status:=.Halted}
    else if wide then s.advancePC
    else if checkRegSPAligned s (Reg.fromSPBits n) then
      if s.mem.canRead (addr false n i s) 4 then (s.writeReg64 (Reg.fromZRBits d) ((s.mem.read32 (addr false n i s)).signExtend 64)).advancePC
      else s.setStatus (.Exception "permission fault")
    else s.setStatus (.Exception "SP alignment fault")
  else {s with status:=.Halted}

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

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (wide reserved : Bool)
    (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (img : bytesAt (dm s) (word wide reserved n i d)) :
    Step p s t ↔ s.status=.Running ∧ t=linuxResult wide reserved n i d s := by
  have raw := (fetched_bytes ..).mpr img
  by_cases run : s.status=.Running
  · simp only [run,true_and,linuxResult]
    by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
    · rw [ite_eq_left good]
      have fetch : p.fetchMem s.mem s.pc=op wide reserved n i d := by
        simp [CpuProgram.fetchMem,good.1,good.2,raw,MemoryOutside.decode_word]
      cases reserved
      · cases wide
        · change p.fetchMem s.mem s.pc=some (.ldr .W64 .W32 true _ _) at fetch
          rw [step_of_fetch p s t _ run fetch (by simp)]
          cases sp : checkRegSPAligned s (Reg.fromSPBits n) <;> cases grant : s.mem.canRead (addr false n i s) 4 <;>
            simp [execInstPure,Mem.readSized,CpuState.writeReg,checkAddrSPAligned,AddrMode.baseReg,
              evalAddrMode,FamilyMemory.base_read,MemWidth.bytes,addr] at grant ⊢ <;> simp [sp,grant]
        · exact step_of_fetch p s t _ run (show p.fetchMem s.mem s.pc=some (.prfm d _) from fetch) (by simp)
      · exact failed p s t run fetch
    · rw [ite_eq_right good]
      apply noFetchStep p s t run
      by_cases align : s.pc.toNat%4=0
      · exact Or.inr (Bool.eq_false_iff.mpr fun ex => good ⟨align,ex⟩)
      · exact Or.inl align
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem original_comparison_iff [VmMeta Meta] (R : State → State → Prop) (proof : interpret outsideMem R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (wide reserved : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (img : bytesAt s.arch (word wide reserved n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    y.status≠.Running := by
  have stuck (t : State) := (exact_original R).mp proof _ s t ⟨MemoryOutside.fixed ..,img⟩
  have step (u : CpuState O Meta) := fullStep p y u wide reserved n i d (rel ▸ img)
  constructor
  · intro bi run
    obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck t nt
  · intro stop
    exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩

def traceTail (wide reserved : Bool) (n : BitVec 5) (i : BitVec 12) (s : Arm64.State) : List Effect :=
  if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
    if reserved then [] else if wide then [.memRead (addr true n i s) 0]
    else if checkRegSPAligned s (Reg.fromSPBits n) && s.mem.canRead (addr false n i s) 4 then
      [.memRead (addr false n i s) 4] ++ (if s.dit then [] else [.nonDit [RegisterOffset.packed false s.mem (addr false n i s)]])
    else []
  else []

theorem fullTrace (p : Program) (s u : Arm64.State) (wide reserved : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (img : bytesAt (dm s) (word wide reserved n i d)) :
    stepEffects p s u=.pc s.pc::traceTail wide reserved n i s := by
  have raw := (fetched_bytes ..).mpr img
  unfold stepEffects CpuProgram.fetchMem traceTail
  by_cases good : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true
  · cases reserved <;> cases wide <;> cases hd : s.dit <;> cases sp : checkRegSPAligned s (Reg.fromSPBits n) <;>
      cases grant : s.mem.canRead ((dm s).regs n+ImmediateMemory.offset false i) 4 <;>
      simp [good,raw,MemoryOutside.decode_word,op,instEffects,instEffectsBase,isDitCovered,
        nonDitDataVals,memDataWords,MemWidth.bytes,RegisterOffset.packed_four,checkAddrSPAligned,AddrMode.baseReg,
        evalAddrMode,addr,FamilyMemory.base_read,hd,sp,grant]
  · rw [ite_eq_right good]
    by_cases align : s.pc.toNat%4=0
    · have ex : s.mem.canExec s.pc 4=false := Bool.eq_false_iff.mpr fun ok => good ⟨align,ok⟩
      simp [align,ex]
    · simp [align]

/-- The actual prefetch discloses its address and advances even for denied
    data or an unaligned SP. Only the instruction fetch needs permission. -/
theorem prefetch_hint (p : Program) (s u : Arm64.State) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (img : bytesAt (dm s) (word true false n i d)) (fetch : s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true) :
    (Step p s u ↔ s.status=.Running ∧ u=s.advancePC) ∧
    stepEffects p s u=[.pc s.pc,.memRead ((dm s).regs n + ImmediateMemory.offset true i) 0] := by
  exact ⟨by simpa only [linuxResult,ite_eq_left fetch,Bool.false_eq_true,↓reduceIte] using
    fullStep p s u true false n i d img, by
      simpa only [traceTail,ite_eq_left fetch,Bool.false_eq_true,↓reduceIte,addr] using
        fullTrace p s u true false n i d img⟩

#print axioms prefetch_hint
#print axioms exact_original
#print axioms source_checked
#print axioms fullStep
#print axioms original_comparison_iff
#print axioms fullTrace
end HOLBridge.Physical.MemOutside

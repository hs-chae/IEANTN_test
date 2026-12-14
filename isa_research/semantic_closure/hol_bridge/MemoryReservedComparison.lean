import MemoryReservedTerms
import MemoryReservedDecode
import RegisterGridComparison

namespace HOLBridge.Physical.ReservedMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt fetched_bytes)
open HOLBridge.MemoryReserved (domain decode_none)

def original (reg : Bool) := if reg then unusedReg else unusedImm9
def guard (reg : Bool) := if reg then unusedRegGuard else unusedImm9Guard

theorem exact_original (reg : Bool) (R : State → State → Prop) : interpret (original reg) R ↔
    ∀ r s t, domain reg r ∧ bytesAt s.arch r → ¬R s t := by
  have shape : interpret (original reg) R ↔ ∀ r s t, interpret (guard reg) R r s t → (R s t ↔ False) := by
    cases reg
    · exact unusedImm9_structure R
    · exact unusedReg_structure R
  have gd (r : BitVec 32) (s t : State) : interpret (guard reg) R r s t ↔ domain reg r ∧ bytesAt s.arch r := by
    have ident : interpret (guard reg) R r s t ↔ domain reg r ∧ MulFamily.byteGuard s.arch r := by cases reg <;> rfl
    rw [ident,MulFamily.byteGuard_iff]
  rw [shape]
  constructor
  · intro law r s t img st
    exact (law r s t ((gd ..).mpr img)).mp st
  · intro law r s t img
    exact ⟨law r s t ((gd ..).mp img),False.elim⟩

theorem fullFetch [VmMeta Meta] (reg : Bool) (p : CpuProgram O Meta) (y : CpuState O Meta)
    (h : domain reg (y.mem.read32 y.pc)) : p.fetchMem y.mem y.pc=none := by
  by_cases align : y.pc.toNat%4=0 <;> cases ex : y.mem.canExec y.pc 4 <;>
    simp [CpuProgram.fetchMem,decode_none reg _ h,align,ex]

theorem fullStep [VmMeta Meta] (reg : Bool) (p : CpuProgram O Meta) (y u : CpuState O Meta)
    (h : domain reg (y.mem.read32 y.pc)) : Step p y u ↔ y.status=.Running ∧ u={y with status:=.Halted} := by
  have fetch := fullFetch reg p y h
  constructor
  · intro st
    cases st with
    | exec run h _ => simp [fetch] at h
    | exec_svc run h _ => simp [fetch] at h
    | halt_unmapped run _ => exact ⟨run,rfl⟩
  · rintro ⟨run,rfl⟩
    exact .halt_unmapped run fetch

theorem fullTrace (reg : Bool) (p : Program) (s t : Arm64.State) (h : domain reg (s.mem.read32 s.pc)) :
    stepEffects p s t=[.pc s.pc] := by simp [stepEffects,fullFetch reg p s h]

theorem comparison [VmMeta Meta] (reg : Bool) (R : State → State → Prop) (org : interpret (original reg) R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (area : domain reg (RegMemory.fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
       y.status≠.Running := by
  have img : bytesAt s.arch (RegMemory.fetchWord s.arch) := (RegMemory.fetchWord_iff ..).mp rfl
  have rwWord : y.mem.read32 y.pc=RegMemory.fetchWord s.arch := (fetched_bytes ..).mpr (rel ▸ img)
  have actual (u : CpuState O Meta) := fullStep reg p y u (rwWord ▸ area)
  have no (t : State) := (exact_original reg R).mp org _ s t ⟨area,img⟩
  constructor
  · intro bi run
    obtain ⟨t,st,_⟩ := bi.2 _ ((actual _).mpr ⟨run,rfl⟩)
    exact no t st
  · intro stop
    exact ⟨fun t st => False.elim (no t st),fun u st => False.elim (stop ((actual u).mp st).1)⟩

#print axioms exact_original
#print axioms fullStep
#print axioms fullTrace
#print axioms comparison
end HOLBridge.Physical.ReservedMemory

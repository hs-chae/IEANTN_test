import PrefetchDecode
import PrefetchTerms
import MemoryOutsideComparison

namespace HOLBridge.Physical.PrefetchRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind HOLBridge.Prefetch
open HOLBridge.FamilyMemory (bytesAt fetched_bytes)
open RegMemory (fetchWord fetchWord_iff)

def original (reg : Bool) := if reg then prfmReg else prfum
def guard (reg : Bool) := if reg then prfmRegGuard else prfumGuard

theorem guard_iff (reg : Bool) (w : BitVec 32) (R : State → State → Prop) (s t : State) :
    interpret (guard reg) R w s t ↔ selected reg w ∧ bytesAt s.arch w := by
  cases reg <;> change (_ ∧ MulFamily.byteGuard s.arch w) ↔ _ <;> rw [MulFamily.byteGuard_iff] <;> rfl

theorem exact_original (reg : Bool) (R : State → State → Prop) : interpret (original reg) R ↔
    ∀ w s t, selected reg w ∧ bytesAt s.arch w → ¬ R s t := by
  have law : interpret (original reg) R ↔ ∀ w s t, interpret (guard reg) R w s t → (R s t ↔ False) := by
    cases reg
    · exact prfum_structure R
    · exact prfmReg_structure R
  rw [law]
  constructor
  · intro h w s t img
    exact (h w s t ((guard_iff ..).mpr img)).mp
  · intro h w s t img
    exact ⟨h w s t ((guard_iff ..).mp img),False.elim⟩

theorem source_checked (reg : Bool) : interpret (original reg) MemOutside.noSource :=
  (exact_original ..).mpr (fun _ _ _ _ f => f)

private theorem nofetch [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta)
    (run : s.status=.Running) (fetch : p.fetchMem s.mem s.pc=none) : Step p s t ↔ t={s with status:=.Halted} := by
  constructor
  · intro st
    cases st with
    | exec _ h _ => simp [fetch] at h
    | exec_svc _ h _ => simp [fetch] at h
    | halt_unmapped => rfl
  · rintro rfl
    exact .halt_unmapped run fetch

abbrev enabled [VmMeta Meta] (reg : Bool) (r : BitVec 32) (s : CpuState O Meta) : Prop :=
  s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ valid reg r=true

theorem fetched [VmMeta Meta] (p : CpuProgram O Meta) (s : CpuState O Meta) (r : BitVec 32) (reg : Bool)
    (raw : selected reg r) (img : bytesAt (dm s) r) :
    p.fetchMem s.mem s.pc=(if enabled reg r s then some (Instr.prfm (r.extractLsb' 0 5) (mode reg r)) else none) := by
  have mem := (fetched_bytes ..).mpr img
  unfold enabled
  by_cases a : s.pc.toNat%4=0 <;> by_cases e : s.mem.canExec s.pc 4=true <;> by_cases v : valid reg r=true <;>
    simp [CpuProgram.fetchMem,a,e,mem,decode_word _ _ raw,op,v]

theorem fullStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (r : BitVec 32) (reg : Bool)
    (raw : selected reg r) (img : bytesAt (dm s) r) :
    Step p s t ↔ s.status=.Running ∧ t=(if enabled reg r s then s.advancePC else {s with status:=.Halted}) := by
  have f := fetched p s r reg raw img
  by_cases run : s.status=.Running
  · rw [and_iff_right run]
    by_cases ok : enabled reg r s
    · rw [ite_eq_left ok] at f ⊢
      exact step_of_fetch p s t _ run f (by simp)
    · rw [ite_eq_right ok] at f ⊢
      exact nofetch p s t run f
  · simp only [run,false_and,iff_false]
    intro st
    cases st <;> contradiction

theorem fullTrace (p : Program) (s u : Arm64.State) (r : BitVec 32) (reg : Bool)
    (raw : selected reg r) (img : bytesAt (dm s) r) :
    stepEffects p s u=.pc s.pc :: (if enabled reg r s then [.memRead (evalAddrMode s (mode reg r)).1 0] else []) := by
  unfold stepEffects
  rw [fetched p s r reg raw img]
  by_cases go : enabled reg r s
  · rw [ite_eq_left go,ite_eq_left go]
    cases dit : s.dit <;> simp [instEffects,instEffectsBase,nonDitDataVals,isDitCovered,dit]
  · rw [ite_eq_right go,ite_eq_right go]

theorem comparison [VmMeta Meta] (reg : Bool) (R : State → State → Prop) (root : interpret (original reg) R)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (raw : selected reg (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    y.status≠.Running := by
  have img := (fetchWord_iff s.arch (fetchWord s.arch)).mp rfl
  have stuck (t : State) := (exact_original ..).mp root _ s t ⟨raw,img⟩
  have step (u : CpuState O Meta) := fullStep p y u _ reg raw (rel ▸ img)
  constructor
  · intro bi run
    obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck t nt
  · intro stop
    exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩

theorem fetched_comparison [VmMeta Meta] (reg : Bool) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (raw : selected reg (fetchWord s.arch)) :
    ((∀ t, MemOutside.noSource s t → ∃ u, Step p y u ∧ Related t u) ∧
      (∀ u, Step p y u → ∃ t, MemOutside.noSource s t ∧ Related t u)) ↔ y.status≠.Running :=
  comparison reg _ (source_checked reg) p s y rel raw

#print axioms exact_original
#print axioms fullStep
#print axioms fullTrace
#print axioms fetched_comparison
end HOLBridge.Physical.PrefetchRow

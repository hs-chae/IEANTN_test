import OriginalClosure.VectorGapFamily
import OriginalClosure.VectorGapTerms
import MemoryReservedComparison

namespace OriginalClosure.VectorGap
open Arm64 HOLBridge HOLBridge.Physical HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)
variable {O V : Type}

abbrev admitted [VmMeta V] (s : CpuState O V) := s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true

theorem fetch [VmMeta V] (p : CpuProgram O V) (s : CpuState O V) {w} (cls : domain w)
    (raw : s.mem.read32 s.pc=w) : p.fetchMem s.mem s.pc=if admitted s then some (actual w) else none := by
  by_cases al : s.pc.toNat%4=0 <;> rcases Bool.eq_false_or_eq_true (s.mem.canExec s.pc 4) with ex|ex <;>
    simp [CpuProgram.fetchMem,admitted,al,ex,raw,decode_original cls]

def result [VmMeta V] (s : CpuState O V) (w : BitVec 32) :=
  if admitted s then {s with status:=.Exception (reason w)} else {s with status:=.Halted}

theorem full_step [VmMeta V] (p : CpuProgram O V) (s t : CpuState O V) {w} (cls : domain w)
    (raw : s.mem.read32 s.pc=w) : Step p s t ↔ s.status=.Running ∧ t=result s w := by
  have src := fetch p s cls raw
  by_cases live : s.status=.Running
  · rw [and_iff_right live]
    by_cases al : admitted s
    · rw [ite_eq_left al] at src
      rw [HOLBridge.DeepMind.step_of_fetch p s t (actual w) live src (by simp [actual]),effect s cls]
      rw [result,ite_eq_left al]
    · rw [ite_eq_right al] at src
      simp only [result,al,ite_false]
      constructor
      · intro edge
        cases edge with
        | exec _ f _ => simp [src] at f
        | exec_svc _ f _ => simp [src] at f
        | halt_unmapped => rfl
      · rintro rfl; exact .halt_unmapped live src
  · simp only [live,false_and,iff_false]
    intro h
    cases h <;> contradiction

def observed (s : Arm64.State) (w : BitVec 32) :=
  vregWords s (w.extractLsb' 5 5) ++ vregWords s (w.extractLsb' 16 5) ++ vregWords s (w.extractLsb' 0 5)

private theorem covered (q u : Bool) (sz : BitVec 2) (hi : BitVec 3) (rm rn rd : BitVec 5) :
    isDitCovered (.simdThreeSame q u sz rm (3#2 ++ hi) rn rd)=true := by
  have all : ∀ (u : Bool) (sz : BitVec 2) (hi : BitVec 3),
      isDitCovered (.simdThreeSame false u sz 0 (3#2 ++ hi) 0 0)=true := by decide +kernel
  exact all u sz hi

theorem trace (p : Program) (s t : Arm64.State) {w} (cls : domain w) (raw : s.mem.read32 s.pc=w) :
    stepEffects p s t=.pc s.pc :: (if admitted s ∧ s.dit=false then [.nonDit (observed s w)] else []) := by
  rw [stepEffects,fetch p s cls raw]
  by_cases al : admitted s
  · rw [ite_eq_left al]
    simp only [actual,instEffects,opcode cls,covered]
    cases s.dit <;> simp [observed,instEffectsBase,nonDitDataVals,vregWords]
    exact al
  · simp [al]

theorem native (R : Physical.State → Physical.State → Prop) : interpret threeSameFP R ↔
    ∀ w s t, domain w ∧ bytesAt s.arch w → ¬R s t := by
  have guard_eq (w : BitVec 32) (s t : Physical.State) :
      interpret threeSameFPGuard R w s t ↔ domain w ∧ bytesAt s.arch w := by
    change (domain w ∧ MulFamily.byteGuard s.arch w) ↔ _
    rw [MulFamily.byteGuard_iff]
  rw [threeSameFP_structure]
  constructor
  · intro rule w s t both; exact (rule w s t ((guard_eq ..).mpr both)).mp
  · intro absent w s t both; exact ⟨absent w s t ((guard_eq ..).mp both),False.elim⟩

theorem compared (p : Program) (s t : Arm64.State) {w} (cls : domain w)
    (raw : s.mem.read32 s.pc=w) {left : Physical.State} (image : bytesAt left.arch w)
    (R : Physical.State → Physical.State → Prop) (cert : interpret threeSameFP R) :
    (∀ u, ¬R left u) ∧ (Step p s t ↔ s.status=.Running ∧ t=result s w) ∧
      stepEffects p s t=.pc s.pc :: (if admitted s ∧ s.dit=false then [.nonDit (observed s w)] else []) :=
  ⟨fun u => (native R).mp cert w left u ⟨cls,image⟩,full_step p s t cls raw,trace p s t cls raw⟩

end OriginalClosure.VectorGap

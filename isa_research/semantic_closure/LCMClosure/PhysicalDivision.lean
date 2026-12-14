import LCMClosure.CheckedDivision
import LCMClosure.DivisionTerms
import MultiplyFormulaTransfer

namespace LCMClosure.PhysicalDivision
open Arm64 HOLBridge HOLBridge.StatePorts HOLBridge.Physical
open UnsignedDivision
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (n m d : BitVec 5) :
    2596276224+(m.toNat*65536+(n.toNat*32+d.toNat))=(word n m d).toNat := by
  unfold word Division.word
  simp only [@cat 27 5,@cat 22 5,@cat 16 6,@cat 11 5]
  simp
  omega

theorem bytes (R : Physical.State → Physical.State → Prop) (n m d : BitVec 5) (s t : Physical.State) :
    interpret xudivGuard R n m d s t ↔ FamilyMemory.bytesAt s.arch (word n m d) := by
  change MulFamily.byteGuard s.arch (BitVec.ofNat 32 (2596276224+(m.toNat*65536+(n.toNat*32+d.toNat)))) ↔ _
  rw [numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

/-- Equality in the transported conclusion is exactly the impossible 0 = 1. -/
theorem exact_original (R : Physical.State → Physical.State → Prop) : interpret xudiv R ↔
    ∀ n m d s t, FamilyMemory.bytesAt s.arch (word n m d) → ¬ R s t := by
  rw [xudiv_structure]
  constructor
  · intro ori n m d s t image step
    exact Nat.zero_ne_one ((ori n m d s t ((bytes ..).mpr image)).mp step)
  · intro law n m d s t image
    exact ⟨fun st => (law n m d s t ((bytes ..).mp image) st).elim,fun h => (Nat.zero_ne_one h).elim⟩

def empty (_ _ : Physical.State) := False
theorem original : interpret xudiv empty := (exact_original empty).mpr (fun _ _ _ _ _ _ => id)

variable {O V : Type} [VmMeta V]

/-- Coverage in all three directions exists exactly when both supported models
    have no transition. On every running Linux entry the original HOL relation
    is empty regardless of the registers, PC alignment, permissions or history. -/
theorem three (p : CpuProgram O V) (s : Physical.State) (d : CpuState O V) (x : FreshA64.State)
    (rel : Related s d) (obs : ArchitecturalEq (FreshTransfer.project d) x) (alignment : Bool)
    (n m rd : BitVec 5) (img : FamilyMemory.bytesAt s.arch (word n m rd)) :
    interpret xudiv empty ∧ ∀ R, interpret xudiv R →
    (((∀ t, R s t → ∃ u v, Step p d u ∧ FreshA64.stepIn (translatedMap d.mem alignment) x=some v ∧
         Related t u ∧ ArchitecturalEq (FreshTransfer.project u) v) ∧
     (∀ u, Step p d u → ∃ t v, R s t ∧ FreshA64.stepIn (translatedMap d.mem alignment) x=some v ∧
         Related t u ∧ ArchitecturalEq (FreshTransfer.project u) v) ∧
     (∀ v, FreshA64.stepIn (translatedMap d.mem alignment) x=some v →
       ∃ t u, R s t ∧ Step p d u ∧ Related t u ∧ ArchitecturalEq (FreshTransfer.project u) v)) ↔
      d.status≠.Running ∧ ¬ CheckedDivision.FetchOK d) := by
  have image := (FamilyMemory.fetched_bytes d _).mpr (rel ▸ img)
  obtain ⟨dm,own,_⟩ := CheckedDivision.full p d x obs alignment n m rd image
  refine ⟨original,fun R proof => ?_⟩
  have absent (t : Physical.State) := (exact_original R).mp proof n m rd s t img
  constructor
  · intro cover
    constructor
    · intro run
      obtain ⟨t,_,ht,_⟩ := cover.2.1 _ ((dm _).mpr ⟨run,rfl⟩)
      exact absent t ht
    · intro good
      obtain ⟨t,_,ht,_⟩ := cover.2.2 _ (own.trans (ite_eq_left good))
      exact absent t ht
  · rintro ⟨stop,denied⟩
    exact ⟨fun t ht => (absent t ht).elim,fun u hu => (stop ((dm _).mp hu).1).elim,
           fun v hv => by simp [own,denied] at hv⟩

theorem actual_words :
    BinaryLCM.site 15=0x40003c ∧ BinaryLCM.loadedWord 15=word 11 2 11 ∧
    BinaryLCM.site 21=0x400054 ∧ BinaryLCM.loadedWord 21=word 11 12 13 ∧
    BinaryLCM.site 25=0x400064 ∧ BinaryLCM.loadedWord 25=word 11 12 13 := by decide +kernel

end LCMClosure.PhysicalDivision

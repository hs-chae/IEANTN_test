import StructureOutsideTerms
import StructureAction
import RegisterGridComparison

namespace HOLBridge.Physical.StructureOutside
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt fetched_bytes)
open HOLBridge.StructureMemory (domain)
open RegMemory (fetchWord fetchWord_iff)

inductive Gap where
  | ctoF | oneNine | threeEleven | five | zero | dPair | tripleNoPost | pairRm0 | pairRm1 | pairRm2 | pairRm3 | pairRm4
  deriving DecidableEq

def all : List Gap := [.ctoF,.oneNine,.threeEleven,.five,.zero,.dPair,.tripleNoPost,.pairRm0,.pairRm1,.pairRm2,.pairRm3,.pairRm4]

structure Certificate where
  mask : BitVec 32
  value : BitVec 32
  original : Expr [] P
  guard : Expr [] (D ⇒ₚ St ⇒ₚ St ⇒ₚ P)

def certificate : Gap → Certificate
  | .ctoF => ⟨0xbf20c000,0x0c00c000,structCtoF,structCtoFGuard⟩
  | .oneNine => ⟨0xbf207000,0x0c001000,structOneNine,structOneNineGuard⟩
  | .threeEleven => ⟨0xbf207000,0x0c003000,structThreeEleven,structThreeElevenGuard⟩
  | .five => ⟨0xbf20f000,0x0c005000,structFive,structFiveGuard⟩
  | .zero => ⟨0xbf20f000,0x0c000000,structZero,structZeroGuard⟩
  | .dPair => ⟨0xff20f000,0x0c00a000,structDPair,structDPairGuard⟩
  | .tripleNoPost => ⟨0xbfa0f000,0x0c004000,structTripleNoPost,structTripleNoPostGuard⟩
  | .pairRm0 => ⟨0xbfa1f000,0x0c808000,structPairRm0,structPairRm0Guard⟩
  | .pairRm1 => ⟨0xbfa3f000,0x0c818000,structPairRm1,structPairRm1Guard⟩
  | .pairRm2 => ⟨0xbfa7f000,0x0c838000,structPairRm2,structPairRm2Guard⟩
  | .pairRm3 => ⟨0xbfaff000,0x0c878000,structPairRm3,structPairRm3Guard⟩
  | .pairRm4 => ⟨0xbfbff000,0x0c8f8000,structPairRm4,structPairRm4Guard⟩

abbrev cube (g : Gap) (r : BitVec 32) := r &&& (certificate g).mask=(certificate g).value
def outside (r : BitVec 32) := all.any fun g => decide (cube g r)

theorem covered (r : BitVec 32) : outside r=true ↔ ∃ g, cube g r := by
  unfold outside
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g,_,h⟩
    exact ⟨g,of_decide_eq_true h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,by cases g <;> decide +kernel,decide_eq_true h⟩

theorem exact_original (g : Gap) (R : State → State → Prop) : interpret (certificate g).original R ↔
    ∀ r s t, cube g r ∧ bytesAt s.arch r → ¬R s t := by
  have shape : interpret (certificate g).original R ↔ ∀ r s t, interpret (certificate g).guard R r s t →
      (R s t ↔ False) := by
    cases g
    · exact structCtoF_structure R
    · exact structOneNine_structure R
    · exact structThreeEleven_structure R
    · exact structFive_structure R
    · exact structZero_structure R
    · exact structDPair_structure R
    · exact structTripleNoPost_structure R
    · exact structPairRm0_structure R
    · exact structPairRm1_structure R
    · exact structPairRm2_structure R
    · exact structPairRm3_structure R
    · exact structPairRm4_structure R
  have guard (r : BitVec 32) (s t : State) : interpret (certificate g).guard R r s t ↔ cube g r ∧ bytesAt s.arch r := by
    have inner : interpret (certificate g).guard R r s t ↔ cube g r ∧ MulFamily.byteGuard s.arch r := by cases g <;> rfl
    rw [inner,MulFamily.byteGuard_iff]
  rw [shape]
  constructor
  · intro law r s t img ht
    exact (law r s t ((guard ..).mpr img)).mp ht
  · intro law r s t img
    exact ⟨law r s t ((guard ..).mp img),False.elim⟩

def originals (R : State → State → Prop) := ∀ g, interpret (certificate g).original R
def noSource (_ _ : State) : Prop := False
theorem all_roots : originals noSource := fun g => (exact_original g _).mpr (fun _ _ _ _ h => h)

theorem stuck (R : State → State → Prop) (org : originals R) (s t : State)
    (out : outside (fetchWord s.arch)=true) : ¬R s t := by
  obtain ⟨g,member⟩ := (covered _).mp out
  exact (exact_original g R).mp (org g) _ s t ⟨member,(fetchWord_iff ..).mp rfl⟩

theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta) (s : State)
    (y : CpuState O Meta) (rel : Related s y) (ar : domain (fetchWord s.arch)) (out : outside (fetchWord s.arch)=true) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔ y.status≠.Running := by
  have img : bytesAt s.arch (fetchWord s.arch) := (fetchWord_iff ..).mp rfl
  have step (u : CpuState O Meta) := StructureMemory.fullStep _ p y u ar ((fetched_bytes ..).mpr (rel ▸ img))
  constructor
  · intro bi run
    obtain ⟨t,st,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck R org s t out st
  · intro stop
    exact ⟨fun t st => False.elim (stuck R org s t out st),fun u st => False.elim (stop ((step u).mp st).1)⟩

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (ar : domain (fetchWord s.arch)) (out : outside (fetchWord s.arch)=true) :
    ((∀ t, noSource s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, noSource s t ∧ Related t u)) ↔
      y.status≠.Running := comparison noSource all_roots p s y rel ar out

#print axioms covered
#print axioms exact_original
#print axioms all_roots
#print axioms stuck
#print axioms fetched_comparison
end HOLBridge.Physical.StructureOutside

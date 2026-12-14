import OriginalClosure.FloatingTerms
import MemoryReservedComparison

namespace OriginalClosure.FloatingAbsence
open HOLBridge HOLBridge.Physical HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)

inductive Cube where
  | scalarAdd | scalarSub | scalarMul | scalarDiv | vectorAdd | halfAdd | vectorMul | halfMul | immediate | signalingCompare
  deriving DecidableEq, Repr

def mask : Cube → BitVec 32
  | .scalarAdd => 0xff20fc00
  | .scalarSub => 0xff20fc00
  | .scalarMul => 0xff20fc00
  | .scalarDiv => 0xff20fc00
  | .vectorAdd => 0xbfa0fc00
  | .halfAdd => 0xbfe0fc00
  | .vectorMul => 0xbfa0fc00
  | .halfMul => 0xbfe0fc00
  | .immediate => 0xff201fe0
  | .signalingCompare => 0xff20fc17

def value : Cube → BitVec 32
  | .scalarAdd => 0x1e202800
  | .scalarSub => 0x1e203800
  | .scalarMul => 0x1e200800
  | .scalarDiv => 0x1e201800
  | .vectorAdd => 0x0e20d400
  | .halfAdd => 0x0e401400
  | .vectorMul => 0x2e20dc00
  | .halfMul => 0x2e401c00
  | .immediate => 0x1e201000
  | .signalingCompare => 0x1e202010

def domain (cube : Cube) (r : BitVec 32) := r &&& mask cube=value cube

def formula : Cube → Expr [] P
  | .scalarAdd => HOLBridge.Physical.scalarAdd
  | .scalarSub => HOLBridge.Physical.scalarSub
  | .scalarMul => HOLBridge.Physical.scalarMul
  | .scalarDiv => HOLBridge.Physical.scalarDiv
  | .vectorAdd => HOLBridge.Physical.vectorAdd
  | .halfAdd => HOLBridge.Physical.halfAdd
  | .vectorMul => HOLBridge.Physical.vectorMul
  | .halfMul => HOLBridge.Physical.halfMul
  | .immediate => HOLBridge.Physical.immediate
  | .signalingCompare => HOLBridge.Physical.signalingCompare

def guardExpr : Cube → Expr [] (D ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  | .scalarAdd => HOLBridge.Physical.scalarAddGuard
  | .scalarSub => HOLBridge.Physical.scalarSubGuard
  | .scalarMul => HOLBridge.Physical.scalarMulGuard
  | .scalarDiv => HOLBridge.Physical.scalarDivGuard
  | .vectorAdd => HOLBridge.Physical.vectorAddGuard
  | .halfAdd => HOLBridge.Physical.halfAddGuard
  | .vectorMul => HOLBridge.Physical.vectorMulGuard
  | .halfMul => HOLBridge.Physical.halfMulGuard
  | .immediate => HOLBridge.Physical.immediateGuard
  | .signalingCompare => HOLBridge.Physical.signalingCompareGuard

theorem exact_original (c : Cube) (R : State → State → Prop) : interpret (formula c) R ↔
    ∀ r s t, domain c r ∧ bytesAt s.arch r → ¬R s t := by
  have shape : interpret (formula c) R ↔
      ∀ r s t, interpret (guardExpr c) R r s t → (R s t ↔ False) := by
    cases c
    · exact HOLBridge.Physical.scalarAdd_structure R
    · exact HOLBridge.Physical.scalarSub_structure R
    · exact HOLBridge.Physical.scalarMul_structure R
    · exact HOLBridge.Physical.scalarDiv_structure R
    · exact HOLBridge.Physical.vectorAdd_structure R
    · exact HOLBridge.Physical.halfAdd_structure R
    · exact HOLBridge.Physical.vectorMul_structure R
    · exact HOLBridge.Physical.halfMul_structure R
    · exact HOLBridge.Physical.immediate_structure R
    · exact HOLBridge.Physical.signalingCompare_structure R
  have gd (r : BitVec 32) (s t : State) :
      interpret (guardExpr c) R r s t ↔ domain c r ∧ bytesAt s.arch r := by
    have ident : interpret (guardExpr c) R r s t ↔ domain c r ∧ MulFamily.byteGuard s.arch r := by cases c <;> rfl
    rw [ident,MulFamily.byteGuard_iff]
  rw [shape]
  constructor
  · intro rule r s t source
    exact (rule r s t ((gd ..).mpr source)).mp
  · intro absent r s t source
    exact ⟨absent r s t ((gd ..).mp source),False.elim⟩

def unavailable (c : Cube) (s : State) : Prop :=
  ∀ (R : State → State → Prop), interpret (formula c) R → ∀ t, ¬R s t

theorem fetched (c : Cube) {s : State} {raw : BitVec 32} (word : bytesAt s.arch raw)
    (inClass : domain c raw) : unavailable c s := by
  intro R cert t
  exact (exact_original c R).mp cert raw s t ⟨inClass,word⟩

/-- Each four-byte certificate excludes any shared successor, independently of
    the extra registers, traces and correspondence chosen on the other machines. -/
theorem no_shared_step {α β} (c : Cube) {s : State} {w : BitVec 32}
    (word : bytesAt s.arch w) (member : domain c w) (R : State → State → Prop)
    (original : interpret (formula c) R) (left : α → Prop) (right : β → Prop) :
    ¬∃ (a : α) (b : β) (t : State), left a ∧ right b ∧ R s t := by
  rintro ⟨_,_,t,_,_,edge⟩
  exact fetched c word member R original t edge

end OriginalClosure.FloatingAbsence

import NarrowRegisterTransfer
import RegisterOutsideTerms
import RegMemoryDispatch

namespace HOLBridge.Physical.RegisterPartition
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt rowWord)
open HOLBridge.Unscaled (Kind)
open HOLBridge.RegisterGrid (word high)
open RegisterNarrow (Key leaf lookup)
set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

inductive Gap where
  | badOption | xSigned | wideWIndex | wideSignedOp | byteXScale
  deriving DecidableEq

structure Rejection where
  maskHigh : BitVec 11
  valueHigh : BitVec 11
  maskOpt : BitVec 3
  valueOpt : BitVec 3
  maskScale : BitVec 1
  valueScale : BitVec 1
  original : Expr [] P
  guard : Expr [] (D ⇒ₚ St ⇒ₚ St ⇒ₚ P)

def rejection : Gap → Rejection
  | .badOption => ⟨505,449,2,0,0,0,badOption,badOptionGuard⟩
  | .xSigned => ⟨505,449,7,7,0,0,xSigned,xSignedGuard⟩
  | .wideWIndex => ⟨1529,1473,3,2,0,0,wideWIndex,wideWIndexGuard⟩
  | .wideSignedOp => ⟨1533,1477,7,3,0,0,wideSignedOp,wideSignedOpGuard⟩
  | .byteXScale => ⟨2045,449,7,3,1,1,byteXScale,byteXScaleGuard⟩
def Rejection.mask (x : Rejection) := x.maskHigh ++ (0#5 ++ x.maskOpt ++ x.maskScale) ++ 3#2 ++ 0#5 ++ 0#5
def Rejection.value (x : Rejection) := x.valueHigh ++ (0#5 ++ x.valueOpt ++ x.valueScale) ++ 2#2 ++ 0#5 ++ 0#5
abbrev selected (g : Gap) (r : BitVec 32) := r &&& (rejection g).mask=(rejection g).value

def maskNat : Gap → Nat
  | .badOption => 0x3f204c00 | .xSigned => 0x3f20ec00 | .wideWIndex => 0xbf206c00
  | .wideSignedOp => 0xbfa0ec00 | .byteXScale => 0xffa0fc00
def valueNat : Gap → Nat
  | .badOption => 0x38200800 | .xSigned => 0x3820e800 | .wideWIndex => 0xb8204800
  | .wideSignedOp => 0xb8a06800 | .byteXScale => 0x38207800

theorem rejected_original (g : Gap) (R : State → State → Prop) : interpret (rejection g).original R ↔
    ∀ r s t, selected g r ∧ bytesAt s.arch r → ¬R s t := by
  have shape : interpret (rejection g).original R ↔ ∀ r s t, interpret (rejection g).guard R r s t →
      (R s t ↔ False) := by
    cases g
    · exact badOption_structure R
    · exact xSigned_structure R
    · exact wideWIndex_structure R
    · exact wideSignedOp_structure R
    · exact byteXScale_structure R
  have gd (r : BitVec 32) (s t : State) : interpret (rejection g).guard R r s t ↔ selected g r ∧ bytesAt s.arch r := by
    have step : interpret (rejection g).guard R r s t ↔
        (r &&& BitVec.ofNat 32 (maskNat g)=BitVec.ofNat 32 (valueNat g)) ∧ MulFamily.byteGuard s.arch r := by cases g <;> rfl
    have masks : BitVec.ofNat 32 (maskNat g)=(rejection g).mask ∧ BitVec.ofNat 32 (valueNat g)=(rejection g).value := by
      cases g <;> decide +kernel
    rw [masks.1,masks.2] at step
    rw [step,MulFamily.byteGuard_iff]
  rw [shape]
  constructor
  · intro law r s t h st
    exact (law r s t ((gd ..).mpr h)).mp st
  · intro law r s t h
    exact ⟨law r s t ((gd ..).mp h),False.elim⟩

inductive Slot where
  | narrow (key : Key)
  | wide (w b : Bool)
  | missing (g : Gap)
  deriving DecidableEq

def slot (k : Kind) (o : BitVec 3) (sh : BitVec 1) : Slot :=
  if !o.getLsbD 1 then .missing .badOption else if o=7#3 then .missing .xSigned else match k with
  | .narrow _ _ _ => match lookup k o sh with | some key => .narrow key | none => .missing .byteXScale
  | .wide w b => if o=3#3 then .wide w b else .missing .wideWIndex
  | .outside _ _ => if o=3#3 then .missing .wideSignedOp else .missing .wideWIndex

abbrev selectedFields (g : Gap) (k : Kind) (o : BitVec 3) (sh : BitVec 1) :=
  high k &&& (rejection g).maskHigh=(rejection g).valueHigh ∧
    o &&& (rejection g).maskOpt=(rejection g).valueOpt ∧ sh &&& (rejection g).maskScale=(rejection g).valueScale

private theorem append_eq {a c : BitVec p} {b d : BitVec q} : a++b=c++d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' q p) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 q) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem mask_word (g : Gap) (k : Kind) (o : BitVec 3) (sh : BitVec 1) (n m d : BitVec 5) :
    selected g (word k o sh n m d) ↔ selectedFields g k o sh := by
  simp only [selected,word,Rejection.mask,Rejection.value,@BitVec.and_append 27 5,@BitVec.and_append 22 5,
    @BitVec.and_append 20 2,@BitVec.and_append 11 9,@BitVec.and_append 8 1,@BitVec.and_append 5 3,BitVec.and_zero,
    @append_eq 27 5,@append_eq 22 5,@append_eq 20 2,@append_eq 11 9,@append_eq 8 1,@append_eq 5 3]
  simp +decide only [selectedFields,and_true,true_and]

theorem gap_fields (k : Kind) (g : Gap) : ∀ (o : BitVec 3) (sh : BitVec 1),
    slot k o sh=.missing g ↔ selectedFields g k o sh := by
  cases_enc k <;> cases g <;> decide +kernel

def correct (k : Kind) (o : BitVec 3) (sh : BitVec 1) : Slot → Bool
  | .narrow key => decide ((leaf key).kind=k ∧ (leaf key).option=o ∧ (leaf key).scaled=sh)
  | .wide w b => decide (k=.wide w b ∧ o=3#3)
  | .missing _ => true

theorem slot_fields (k : Kind) : ∀ (o : BitVec 3) (sh : BitVec 1), correct k o sh (slot k o sh)=true := by
  cases_enc k <;> decide +kernel

theorem narrow_slot (key : Key) : slot (leaf key).kind (leaf key).option (leaf key).scaled=.narrow key := by
  cases key <;> rfl

theorem wide_slot (w b : Bool) (s : BitVec 1) : slot (.wide w b) 3#3 s=.wide w b := rfl

theorem wide_word (w b : Bool) (sh : BitVec 1) (n m d : BitVec 5) :
    word (.wide w b) 3#3 sh n m d=rowWord w b n m d sh := by
  have cat {j l : Nat} (x : BitVec j) (y : BitVec l) : (x++y).toNat=x.toNat*2^l+y.toNat := by
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]
  have regroup (x : BitVec 11) : x++(m++3#3++sh)=x++m++3#3++sh := by
    apply BitVec.eq_of_toNat_eq
    simp only [@cat 11 9,@cat 8 1,@cat 5 3,@cat 19 1,@cat 16 3,@cat 11 5]
    omega
  unfold word
  rw [regroup]
  cases w <;> cases b <;> rfl

def rawSlot (r : BitVec 32) := slot (Unscaled.kind r) (r.extractLsb' 13 3) (r.extractLsb' 12 1)

#print axioms rejected_original
#print axioms mask_word
#print axioms gap_fields
#print axioms slot_fields
#print axioms wide_word
end HOLBridge.Physical.RegisterPartition

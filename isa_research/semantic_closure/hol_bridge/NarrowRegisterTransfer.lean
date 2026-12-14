import NarrowRegisterTerms
import RegisterGridAction
import NarrowMemoryTransfer
import RegMemoryDispatch

namespace HOLBridge.Physical.RegisterNarrow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready zr)
open HOLBridge.Unscaled (Kind)
open HOLBridge.RegisterGrid (word address)
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000

inductive Key where
  | rBstoreUXTWS0
  | rBstoreUXTWS1
  | rBstoreXS0
  | rBstoreSXTWS0
  | rBstoreSXTWS1
  | rBloadUXTWS0
  | rBloadUXTWS1
  | rBloadXS0
  | rBloadSXTWS0
  | rBloadSXTWS1
  | rBsignedXUXTWS0
  | rBsignedXUXTWS1
  | rBsignedXXS0
  | rBsignedXXS1
  | rBsignedXSXTWS0
  | rBsignedXSXTWS1
  | rBsignedWUXTWS0
  | rBsignedWUXTWS1
  | rBsignedWXS0
  | rBsignedWXS1
  | rBsignedWSXTWS0
  | rBsignedWSXTWS1
  | rHstoreUXTWS0
  | rHstoreUXTWS1
  | rHstoreXS0
  | rHstoreXS1
  | rHstoreSXTWS0
  | rHstoreSXTWS1
  | rHloadUXTWS0
  | rHloadUXTWS1
  | rHloadXS0
  | rHloadXS1
  | rHloadSXTWS0
  | rHloadSXTWS1
  | rHsignedXUXTWS0
  | rHsignedXUXTWS1
  | rHsignedXXS0
  | rHsignedXXS1
  | rHsignedXSXTWS0
  | rHsignedXSXTWS1
  | rHsignedWUXTWS0
  | rHsignedWUXTWS1
  | rHsignedWXS0
  | rHsignedWXS1
  | rHsignedWSXTWS0
  | rHsignedWSXTWS1
  deriving DecidableEq

structure Leaf where
  half : Bool
  sign : Bool
  control : Bool
  option : BitVec 3
  scaled : BitVec 1
  original : Expr [] P
  guard : Expr [] (I ⇒ₚ I ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  outcome : Expr [] (I ⇒ₚ I ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)

def leaf : Key → Leaf
  | .rBstoreUXTWS0 => ⟨false,false,false,2,0,rBstoreUXTWS0,rBstoreUXTWS0Guard,rBstoreUXTWS0Outcome⟩
  | .rBstoreUXTWS1 => ⟨false,false,false,2,1,rBstoreUXTWS1,rBstoreUXTWS1Guard,rBstoreUXTWS1Outcome⟩
  | .rBstoreXS0 => ⟨false,false,false,3,0,rBstoreXS0,rBstoreXS0Guard,rBstoreXS0Outcome⟩
  | .rBstoreSXTWS0 => ⟨false,false,false,6,0,rBstoreSXTWS0,rBstoreSXTWS0Guard,rBstoreSXTWS0Outcome⟩
  | .rBstoreSXTWS1 => ⟨false,false,false,6,1,rBstoreSXTWS1,rBstoreSXTWS1Guard,rBstoreSXTWS1Outcome⟩
  | .rBloadUXTWS0 => ⟨false,false,true,2,0,rBloadUXTWS0,rBloadUXTWS0Guard,rBloadUXTWS0Outcome⟩
  | .rBloadUXTWS1 => ⟨false,false,true,2,1,rBloadUXTWS1,rBloadUXTWS1Guard,rBloadUXTWS1Outcome⟩
  | .rBloadXS0 => ⟨false,false,true,3,0,rBloadXS0,rBloadXS0Guard,rBloadXS0Outcome⟩
  | .rBloadSXTWS0 => ⟨false,false,true,6,0,rBloadSXTWS0,rBloadSXTWS0Guard,rBloadSXTWS0Outcome⟩
  | .rBloadSXTWS1 => ⟨false,false,true,6,1,rBloadSXTWS1,rBloadSXTWS1Guard,rBloadSXTWS1Outcome⟩
  | .rBsignedXUXTWS0 => ⟨false,true,false,2,0,rBsignedXUXTWS0,rBsignedXUXTWS0Guard,rBsignedXUXTWS0Outcome⟩
  | .rBsignedXUXTWS1 => ⟨false,true,false,2,1,rBsignedXUXTWS1,rBsignedXUXTWS1Guard,rBsignedXUXTWS1Outcome⟩
  | .rBsignedXXS0 => ⟨false,true,false,3,0,rBsignedXXS0,rBsignedXXS0Guard,rBsignedXXS0Outcome⟩
  | .rBsignedXXS1 => ⟨false,true,false,3,1,rBsignedXXS1,rBsignedXXS1Guard,rBsignedXXS1Outcome⟩
  | .rBsignedXSXTWS0 => ⟨false,true,false,6,0,rBsignedXSXTWS0,rBsignedXSXTWS0Guard,rBsignedXSXTWS0Outcome⟩
  | .rBsignedXSXTWS1 => ⟨false,true,false,6,1,rBsignedXSXTWS1,rBsignedXSXTWS1Guard,rBsignedXSXTWS1Outcome⟩
  | .rBsignedWUXTWS0 => ⟨false,true,true,2,0,rBsignedWUXTWS0,rBsignedWUXTWS0Guard,rBsignedWUXTWS0Outcome⟩
  | .rBsignedWUXTWS1 => ⟨false,true,true,2,1,rBsignedWUXTWS1,rBsignedWUXTWS1Guard,rBsignedWUXTWS1Outcome⟩
  | .rBsignedWXS0 => ⟨false,true,true,3,0,rBsignedWXS0,rBsignedWXS0Guard,rBsignedWXS0Outcome⟩
  | .rBsignedWXS1 => ⟨false,true,true,3,1,rBsignedWXS1,rBsignedWXS1Guard,rBsignedWXS1Outcome⟩
  | .rBsignedWSXTWS0 => ⟨false,true,true,6,0,rBsignedWSXTWS0,rBsignedWSXTWS0Guard,rBsignedWSXTWS0Outcome⟩
  | .rBsignedWSXTWS1 => ⟨false,true,true,6,1,rBsignedWSXTWS1,rBsignedWSXTWS1Guard,rBsignedWSXTWS1Outcome⟩
  | .rHstoreUXTWS0 => ⟨true,false,false,2,0,rHstoreUXTWS0,rHstoreUXTWS0Guard,rHstoreUXTWS0Outcome⟩
  | .rHstoreUXTWS1 => ⟨true,false,false,2,1,rHstoreUXTWS1,rHstoreUXTWS1Guard,rHstoreUXTWS1Outcome⟩
  | .rHstoreXS0 => ⟨true,false,false,3,0,rHstoreXS0,rHstoreXS0Guard,rHstoreXS0Outcome⟩
  | .rHstoreXS1 => ⟨true,false,false,3,1,rHstoreXS1,rHstoreXS1Guard,rHstoreXS1Outcome⟩
  | .rHstoreSXTWS0 => ⟨true,false,false,6,0,rHstoreSXTWS0,rHstoreSXTWS0Guard,rHstoreSXTWS0Outcome⟩
  | .rHstoreSXTWS1 => ⟨true,false,false,6,1,rHstoreSXTWS1,rHstoreSXTWS1Guard,rHstoreSXTWS1Outcome⟩
  | .rHloadUXTWS0 => ⟨true,false,true,2,0,rHloadUXTWS0,rHloadUXTWS0Guard,rHloadUXTWS0Outcome⟩
  | .rHloadUXTWS1 => ⟨true,false,true,2,1,rHloadUXTWS1,rHloadUXTWS1Guard,rHloadUXTWS1Outcome⟩
  | .rHloadXS0 => ⟨true,false,true,3,0,rHloadXS0,rHloadXS0Guard,rHloadXS0Outcome⟩
  | .rHloadXS1 => ⟨true,false,true,3,1,rHloadXS1,rHloadXS1Guard,rHloadXS1Outcome⟩
  | .rHloadSXTWS0 => ⟨true,false,true,6,0,rHloadSXTWS0,rHloadSXTWS0Guard,rHloadSXTWS0Outcome⟩
  | .rHloadSXTWS1 => ⟨true,false,true,6,1,rHloadSXTWS1,rHloadSXTWS1Guard,rHloadSXTWS1Outcome⟩
  | .rHsignedXUXTWS0 => ⟨true,true,false,2,0,rHsignedXUXTWS0,rHsignedXUXTWS0Guard,rHsignedXUXTWS0Outcome⟩
  | .rHsignedXUXTWS1 => ⟨true,true,false,2,1,rHsignedXUXTWS1,rHsignedXUXTWS1Guard,rHsignedXUXTWS1Outcome⟩
  | .rHsignedXXS0 => ⟨true,true,false,3,0,rHsignedXXS0,rHsignedXXS0Guard,rHsignedXXS0Outcome⟩
  | .rHsignedXXS1 => ⟨true,true,false,3,1,rHsignedXXS1,rHsignedXXS1Guard,rHsignedXXS1Outcome⟩
  | .rHsignedXSXTWS0 => ⟨true,true,false,6,0,rHsignedXSXTWS0,rHsignedXSXTWS0Guard,rHsignedXSXTWS0Outcome⟩
  | .rHsignedXSXTWS1 => ⟨true,true,false,6,1,rHsignedXSXTWS1,rHsignedXSXTWS1Guard,rHsignedXSXTWS1Outcome⟩
  | .rHsignedWUXTWS0 => ⟨true,true,true,2,0,rHsignedWUXTWS0,rHsignedWUXTWS0Guard,rHsignedWUXTWS0Outcome⟩
  | .rHsignedWUXTWS1 => ⟨true,true,true,2,1,rHsignedWUXTWS1,rHsignedWUXTWS1Guard,rHsignedWUXTWS1Outcome⟩
  | .rHsignedWXS0 => ⟨true,true,true,3,0,rHsignedWXS0,rHsignedWXS0Guard,rHsignedWXS0Outcome⟩
  | .rHsignedWXS1 => ⟨true,true,true,3,1,rHsignedWXS1,rHsignedWXS1Guard,rHsignedWXS1Outcome⟩
  | .rHsignedWSXTWS0 => ⟨true,true,true,6,0,rHsignedWSXTWS0,rHsignedWSXTWS0Guard,rHsignedWSXTWS0Outcome⟩
  | .rHsignedWSXTWS1 => ⟨true,true,true,6,1,rHsignedWSXTWS1,rHsignedWSXTWS1Guard,rHsignedWSXTWS1Outcome⟩
def Leaf.kind (x : Leaf) := Kind.narrow x.half x.sign x.control
def Leaf.word (x : Leaf) (n m d : BitVec 5) := RegisterGrid.word x.kind x.option x.scaled n m d
def Leaf.numeral (x : Leaf) (n m d : BitVec 5) : Nat :=
  (RegisterGrid.high x.kind).toNat*2^21 + x.option.toNat*8192 + x.scaled.toNat*4096 + 2048 +
  (m.toNat*65536+(n.toNat*32+d.toNat))

private theorem cat (x : BitVec j) (y : BitVec k) : (x++y).toNat=x.toNat*2^k+y.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]

theorem numeric (x : Leaf) (n m d : BitVec 5) : x.numeral n m d=(x.word n m d).toNat := by
  simp only [Leaf.numeral,Leaf.word,word,@cat 27 5,@cat 22 5,@cat 20 2,@cat 11 9,@cat 8 1,@cat 5 3,
    BitVec.toNat_ofNat]
  omega

def all : List Key := [
  .rBstoreUXTWS0,.rBstoreUXTWS1,.rBstoreXS0,.rBstoreSXTWS0,
  .rBstoreSXTWS1,.rBloadUXTWS0,.rBloadUXTWS1,.rBloadXS0,
  .rBloadSXTWS0,.rBloadSXTWS1,.rBsignedXUXTWS0,.rBsignedXUXTWS1,
  .rBsignedXXS0,.rBsignedXXS1,.rBsignedXSXTWS0,.rBsignedXSXTWS1,
  .rBsignedWUXTWS0,.rBsignedWUXTWS1,.rBsignedWXS0,.rBsignedWXS1,
  .rBsignedWSXTWS0,.rBsignedWSXTWS1,.rHstoreUXTWS0,.rHstoreUXTWS1,
  .rHstoreXS0,.rHstoreXS1,.rHstoreSXTWS0,.rHstoreSXTWS1,
  .rHloadUXTWS0,.rHloadUXTWS1,.rHloadXS0,.rHloadXS1,
  .rHloadSXTWS0,.rHloadSXTWS1,.rHsignedXUXTWS0,.rHsignedXUXTWS1,
  .rHsignedXXS0,.rHsignedXXS1,.rHsignedXSXTWS0,.rHsignedXSXTWS1,
  .rHsignedWUXTWS0,.rHsignedWUXTWS1,.rHsignedWXS0,.rHsignedWXS1,
  .rHsignedWSXTWS0,.rHsignedWSXTWS1]

def lookup (k : Kind) (o : BitVec 3) (sh : BitVec 1) := all.find? fun key =>
  let x := leaf key
  decide (x.kind=k ∧ x.option=o ∧ x.scaled=sh)

theorem lookup_self (k : Key) : lookup (leaf k).kind (leaf k).option (leaf k).scaled=some k := by
  cases k <;> rfl

theorem lookup_fields (k : Kind) (o : BitVec 3) (sh : BitVec 1) (key : Key)
    (found : lookup k o sh=some key) : (leaf key).kind=k ∧ (leaf key).option=o ∧ (leaf key).scaled=sh := by
  let predicate (v : Key) := decide ((leaf v).kind=k ∧ (leaf v).option=o ∧ (leaf v).scaled=sh)
  have ok : predicate key=true := List.find?_some (p:=predicate) (l:=all) found
  exact of_decide_eq_true ok

theorem guard_iff (k : Key) (R : State → State → Prop) (n m d : BitVec 5) (s t : State) :
    interpret (leaf k).guard R n m d s t ↔ bytesAt s.arch ((leaf k).word n m d) := by
  have form : interpret (leaf k).guard R n m d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 ((leaf k).numeral n m d)) := by cases k <;> rfl
  rw [form,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

def sourceStep (k : Key) (n m d : BitVec 5) (s t : State) := interpret (leaf k).outcome (fun _ _ => False) n m d s t

private def index (x : Leaf) (a : Arch) (m : BitVec 5) :=
  let v := zr a m
  let extended := if x.option=2#3 then (v.truncate 32).zeroExtend 64
    else if x.option=6#3 then (v.truncate 32).signExtend 64 else v
  if x.half && x.scaled=1#1 then extended <<< 1 else extended

theorem exact_wires (k : Key) (R : State → State → Prop) (n m d : BitVec 5) (s t : State) :
    let x := leaf k
    interpret x.outcome R n m d s t ↔ s.arch.pc.toNat%4=0 ∧
      (ready s.arch n → Narrow.postAt x.half x.sign x.control (s.arch.regs n + index x s.arch m) d s=t) := by
  cases k <;> rfl

private theorem index_eq (k : Key) (a : Arch) (m : BitVec 5) :
    index (leaf k) a m=RegisterGrid.offset (leaf k).kind (leaf k).option (leaf k).scaled a m := by
  cases k <;> simp [index,leaf,Leaf.kind,RegisterGrid.offset,RegisterGrid.sizeBits,RegisterGrid.high,
    Unscaled.high,NarrowWriteback.high,extendVal,ExtendType.ofBits] <;> rfl

theorem outcome_iff [VmMeta Meta] (k : Key) (R : State → State → Prop) (n m d : BitVec 5)
    (s : CpuState O Meta) (h : History) (t : State) :
    let x := leaf k
    let ea := address x.kind x.option x.scaled (dm s) n m
    interpret x.outcome R n m d ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (Unscaled.result x.kind s ea d),Narrow.event x.half x.sign x.control ea::h⟩) := by
  have wires := exact_wires k R n m d ⟨dm s,h⟩ t
  dsimp only at wires ⊢
  refine wires.trans ?_
  rw [index_eq,Narrow.post_at]
  apply and_congr Iff.rfl
  exact imp_congr_right fun _ => eq_comm

theorem exact_original (k : Key) (R : State → State → Prop) : interpret (leaf k).original R ↔
    ∀ n m d s t, bytesAt s.arch ((leaf k).word n m d) → (R s t ↔ sourceStep k n m d s t) := by
  have shape : interpret (leaf k).original R ↔ ∀ n m d s t, interpret (leaf k).guard R n m d s t →
      (R s t ↔ interpret (leaf k).outcome R n m d s t) := by
    cases k
    · exact rBstoreUXTWS0_structure R
    · exact rBstoreUXTWS1_structure R
    · exact rBstoreXS0_structure R
    · exact rBstoreSXTWS0_structure R
    · exact rBstoreSXTWS1_structure R
    · exact rBloadUXTWS0_structure R
    · exact rBloadUXTWS1_structure R
    · exact rBloadXS0_structure R
    · exact rBloadSXTWS0_structure R
    · exact rBloadSXTWS1_structure R
    · exact rBsignedXUXTWS0_structure R
    · exact rBsignedXUXTWS1_structure R
    · exact rBsignedXXS0_structure R
    · exact rBsignedXXS1_structure R
    · exact rBsignedXSXTWS0_structure R
    · exact rBsignedXSXTWS1_structure R
    · exact rBsignedWUXTWS0_structure R
    · exact rBsignedWUXTWS1_structure R
    · exact rBsignedWXS0_structure R
    · exact rBsignedWXS1_structure R
    · exact rBsignedWSXTWS0_structure R
    · exact rBsignedWSXTWS1_structure R
    · exact rHstoreUXTWS0_structure R
    · exact rHstoreUXTWS1_structure R
    · exact rHstoreXS0_structure R
    · exact rHstoreXS1_structure R
    · exact rHstoreSXTWS0_structure R
    · exact rHstoreSXTWS1_structure R
    · exact rHloadUXTWS0_structure R
    · exact rHloadUXTWS1_structure R
    · exact rHloadXS0_structure R
    · exact rHloadXS1_structure R
    · exact rHloadSXTWS0_structure R
    · exact rHloadSXTWS1_structure R
    · exact rHsignedXUXTWS0_structure R
    · exact rHsignedXUXTWS1_structure R
    · exact rHsignedXXS0_structure R
    · exact rHsignedXXS1_structure R
    · exact rHsignedXSXTWS0_structure R
    · exact rHsignedXSXTWS1_structure R
    · exact rHsignedWUXTWS0_structure R
    · exact rHsignedWUXTWS1_structure R
    · exact rHsignedWXS0_structure R
    · exact rHsignedWXS1_structure R
    · exact rHsignedWSXTWS0_structure R
    · exact rHsignedWSXTWS1_structure R
  refine shape.trans ⟨fun h n m d s t img => ?_,fun h n m d s t img => ?_⟩
  · exact (h n m d s t ((guard_iff ..).mpr img)).trans ((exact_wires ..).trans (exact_wires ..).symm)
  · exact (h n m d s t ((guard_iff ..).mp img)).trans ((exact_wires ..).trans (exact_wires ..).symm).symm

#print axioms lookup_fields
#print axioms exact_wires
#print axioms outcome_iff
#print axioms exact_original
end HOLBridge.Physical.RegisterNarrow

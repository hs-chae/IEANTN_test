import StructureOneTerms
import StructureOutsideCounts
import WritebackAction
import NarrowRegisterTransfer

namespace HOLBridge.Physical.StructureOne
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

structure Leaf where
  original : Expr [] P
  guard : Expr [] (I ⇒ₚ I ⇒ₚ Lane4 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)
  outcome : Expr [] (I ⇒ₚ I ⇒ₚ Lane4 ⇒ₚ I ⇒ₚ St ⇒ₚ St ⇒ₚ P)

def leaf : Bool → Bool → Bool → Leaf
  | false,false,false => ⟨v1DstoreBase,v1DstoreBaseGuard,v1DstoreBaseOutcome⟩
  | false,false,true => ⟨v1DstorePost,v1DstorePostGuard,v1DstorePostOutcome⟩
  | false,true,false => ⟨v1DloadBase,v1DloadBaseGuard,v1DloadBaseOutcome⟩
  | false,true,true => ⟨v1DloadPost,v1DloadPostGuard,v1DloadPostOutcome⟩
  | true,false,false => ⟨v1QstoreBase,v1QstoreBaseGuard,v1QstoreBaseOutcome⟩
  | true,false,true => ⟨v1QstorePost,v1QstorePostGuard,v1QstorePostOutcome⟩
  | true,true,false => ⟨v1QloadBase,v1QloadBaseGuard,v1QloadBaseOutcome⟩
  | true,true,true => ⟨v1QloadPost,v1QloadPostGuard,v1QloadPostOutcome⟩

def word (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  StructureOutside.word wb q ld 7 z n (if wb then m else 0) d

def numeral (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  (0x0c007000+(if q then 0x40000000 else 0)+(if ld then 0x400000 else 0)+(if wb then 0x800000 else 0))+
    (if wb then m.toNat*65536+(z.toNat*1024+(n.toNat*32+d.toNat)) else z.toNat*1024+(n.toNat*32+d.toNat))

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (q ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    numeral q ld wb n m z d=(word q ld wb n m z d).toNat := by
  unfold word StructureOutside.word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 16 4,@cat 11 5,@cat 10 1,@cat 9 1,@cat 8 1,@cat 2 6,@cat 1 1]
  cases q <;> cases ld <;> cases wb <;> simp [numeral] <;> omega

theorem guard_iff (q ld wb : Bool) (R : State → State → Prop) (n m : BitVec 5) (z : BitVec 2)
    (d : BitVec 5) (s t : State) : interpret (leaf q ld wb).guard R n m z d s t ↔ bytesAt s.arch (word q ld wb n m z d) := by
  have eqn : interpret (leaf q ld wb).guard R n m z d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral q ld wb n m z d)) := by
    cases q <;> cases ld <;> cases wb <;> rfl
  rw [eqn,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

def width (q : Bool) : Nat := if q then 16 else 8
def inc (q : Bool) (a : Arch) (m : BitVec 5) := if m=31#5 then BitVec.ofNat 64 (width q) else a.regs m
def loadVec (q : Bool) (a : BitVec 64) (m : BitVec 64 → BitVec 8) : BitVec 128 :=
  if q then WideByteMap.read128 a m else (WideByteMap.read64 a m).zeroExtend 128
def storeVec (q : Bool) (a : BitVec 64) (v : BitVec 128) (m : BitVec 64 → BitVec 8) :=
  if q then WideByteMap.writeSpan 16 a v m else WideByteMap.writeSpan 8 a (v.truncate 64) m

def after (q ld wb : Bool) (n m d : BitVec 5) (s : State) :=
  let a := s.arch.regs n
  let rs := if wb then fun j => if j=n then a+inc q s.arch m else s.arch.regs j else s.arch.regs
  let vs := if ld then fun j => if j=d then loadVec q a s.arch.bytes else s.arch.vectors j else s.arch.vectors
  let bs := if ld then s.arch.bytes else storeVec q a (s.arch.vectors d) s.arch.bytes
  let ev : EventPorts.Payload := .inl (if ld then .inl (a,width q) else .inr (a,width q))
  (⟨⟨s.arch.pc+4,rs,vs,s.arch.flags,bs⟩,ev::s.history⟩ : State)

def graph (q ld wb : Bool) (n m d : BitVec 5) (s t : State) :=
  s.arch.pc.toNat%4=0 ∧ (ready s.arch n → after q ld wb n m d s=t)

theorem wires (q ld wb : Bool) (R : State → State → Prop) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (s t : State) :
    interpret (leaf q ld wb).outcome R n m z d s t ↔ graph q ld wb n m d s t := by
  cases q <;> cases ld <;> cases wb <;> rfl

theorem exact_original (q ld wb : Bool) (R : State → State → Prop) : interpret (leaf q ld wb).original R ↔
    ∀ n m z d s t, bytesAt s.arch (word q ld wb n m z d) → (R s t ↔ graph q ld wb n m d s t) := by
  have shape : interpret (leaf q ld wb).original R ↔ ∀ n m z d s t, interpret (leaf q ld wb).guard R n m z d s t →
      (R s t ↔ interpret (leaf q ld wb).outcome R n m z d s t) := by
    cases q <;> cases ld <;> cases wb
    · exact v1DstoreBase_structure R
    · exact v1DstorePost_structure R
    · exact v1DloadBase_structure R
    · exact v1DloadPost_structure R
    · exact v1QstoreBase_structure R
    · exact v1QstorePost_structure R
    · exact v1QloadBase_structure R
    · exact v1QloadPost_structure R

  constructor
  · intro org n m z d s t img
    exact ((shape.mp org) n m z d s t ((guard_iff ..).mpr img)).trans (wires ..)
  · intro law
    exact shape.mpr (fun n m z d s t h => (law n m z d s t ((guard_iff ..).mp h)).trans (wires ..).symm)

#print axioms numeric
#print axioms wires
#print axioms exact_original
end HOLBridge.Physical.StructureOne

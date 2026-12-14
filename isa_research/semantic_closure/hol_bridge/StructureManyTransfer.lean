import StructureManyTerms
import StructureManyLayout

namespace HOLBridge.Physical.StructureMany
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

def leaf : Shape → Bool → Bool → StructureOne.Leaf
  | .q2,false,false => ⟨v2QstoreBase,v2QstoreBaseGuard,v2QstoreBaseOutcome⟩
  | .q2,false,true => ⟨v2QstorePost,v2QstorePostGuard,v2QstorePostOutcome⟩
  | .q2,true,false => ⟨v2QloadBase,v2QloadBaseGuard,v2QloadBaseOutcome⟩
  | .q2,true,true => ⟨v2QloadPost,v2QloadPostGuard,v2QloadPostOutcome⟩
  | .d3,false,false => ⟨v3DstoreBase,v3DstoreBaseGuard,v3DstoreBaseOutcome⟩
  | .d3,false,true => ⟨v3DstorePost,v3DstorePostGuard,v3DstorePostOutcome⟩
  | .d3,true,false => ⟨v3DloadBase,v3DloadBaseGuard,v3DloadBaseOutcome⟩
  | .d3,true,true => ⟨v3DloadPost,v3DloadPostGuard,v3DloadPostOutcome⟩
  | .q3,false,false => ⟨v3QstoreBase,v3QstoreBaseGuard,v3QstoreBaseOutcome⟩
  | .q3,false,true => ⟨v3QstorePost,v3QstorePostGuard,v3QstorePostOutcome⟩
  | .q3,true,false => ⟨v3QloadBase,v3QloadBaseGuard,v3QloadBaseOutcome⟩
  | .q3,true,true => ⟨v3QloadPost,v3QloadPostGuard,v3QloadPostOutcome⟩
  | .d4,false,false => ⟨v4DstoreBase,v4DstoreBaseGuard,v4DstoreBaseOutcome⟩
  | .d4,false,true => ⟨v4DstorePost,v4DstorePostGuard,v4DstorePostOutcome⟩
  | .d4,true,false => ⟨v4DloadBase,v4DloadBaseGuard,v4DloadBaseOutcome⟩
  | .d4,true,true => ⟨v4DloadPost,v4DloadPostGuard,v4DloadPostOutcome⟩
  | .q4,false,false => ⟨v4QstoreBase,v4QstoreBaseGuard,v4QstoreBaseOutcome⟩
  | .q4,false,true => ⟨v4QstorePost,v4QstorePostGuard,v4QstorePostOutcome⟩
  | .q4,true,false => ⟨v4QloadBase,v4QloadBaseGuard,v4QloadBaseOutcome⟩
  | .q4,true,true => ⟨v4QloadPost,v4QloadPostGuard,v4QloadPostOutcome⟩

def numeral (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :=
  (0x0c000000+(opcode sh).toNat*4096+(if wide sh then 0x40000000 else 0)+(if ld then 0x400000 else 0)+(if wb then 0x800000 else 0))+
    (if wb then m.toNat*65536+(z.toNat*1024+(n.toNat*32+d.toNat)) else z.toNat*1024+(n.toNat*32+d.toNat))

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (sh : Shape) (ld wb : Bool) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) :
    numeral sh ld wb n m z d=(word sh ld wb n m z d).toNat := by
  unfold word StructureOutside.word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 16 4,@cat 11 5,@cat 10 1,@cat 9 1,@cat 8 1,@cat 2 6,@cat 1 1]
  cases sh <;> cases ld <;> cases wb <;> simp [numeral,wide,opcode] <;> omega

theorem guard_iff (sh : Shape) (ld wb : Bool) (R : State → State → Prop) (n m : BitVec 5) (z : BitVec 2)
    (d : BitVec 5) (s t : State) : interpret (leaf sh ld wb).guard R n m z d s t ↔ bytesAt s.arch (word sh ld wb n m z d) := by
  have eqn : interpret (leaf sh ld wb).guard R n m z d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral sh ld wb n m z d)) := by
    cases sh <;> cases ld <;> cases wb <;> rfl
  rw [eqn,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

theorem wires (sh : Shape) (ld wb : Bool) (R : State → State → Prop) (n m : BitVec 5) (z : BitVec 2) (d : BitVec 5) (s t : State) :
    interpret (leaf sh ld wb).outcome R n m z d s t ↔ graph sh ld wb n m d s t := by
  cases sh <;> cases ld <;> cases wb <;>
    simp only [graph,after,wide,count,loadRegs,storeRegs,StructureOne.width,Bool.false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl

theorem exact_original (sh : Shape) (ld wb : Bool) (R : State → State → Prop) : interpret (leaf sh ld wb).original R ↔
    ∀ n m z d s t, bytesAt s.arch (word sh ld wb n m z d) → (R s t ↔ graph sh ld wb n m d s t) := by
  have shape : interpret (leaf sh ld wb).original R ↔ ∀ n m z d s t, interpret (leaf sh ld wb).guard R n m z d s t →
      (R s t ↔ interpret (leaf sh ld wb).outcome R n m z d s t) := by
    cases sh <;> cases ld <;> cases wb
    · exact v2QstoreBase_structure R
    · exact v2QstorePost_structure R
    · exact v2QloadBase_structure R
    · exact v2QloadPost_structure R
    · exact v3DstoreBase_structure R
    · exact v3DstorePost_structure R
    · exact v3DloadBase_structure R
    · exact v3DloadPost_structure R
    · exact v3QstoreBase_structure R
    · exact v3QstorePost_structure R
    · exact v3QloadBase_structure R
    · exact v3QloadPost_structure R
    · exact v4DstoreBase_structure R
    · exact v4DstorePost_structure R
    · exact v4DloadBase_structure R
    · exact v4DloadPost_structure R
    · exact v4QstoreBase_structure R
    · exact v4QstorePost_structure R
    · exact v4QloadBase_structure R
    · exact v4QloadPost_structure R

  constructor
  · intro org n m z d s t img
    exact ((shape.mp org) n m z d s t ((guard_iff ..).mpr img)).trans (wires ..)
  · intro law
    exact shape.mpr (fun n m z d s t h => (law n m z d s t ((guard_iff ..).mp h)).trans (wires ..).symm)

#print axioms numeric
#print axioms wires
#print axioms exact_original
end HOLBridge.Physical.StructureMany

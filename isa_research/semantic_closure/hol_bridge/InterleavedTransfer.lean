import InterleavedTerms
import InterleavedLayout

namespace HOLBridge.Physical.Interleaved
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

def leaf : Shape → Element → Bool → StructureOne.Leaf
  | .d2base,.b,false => ⟨il2DBase0Store,il2DBase0StoreGuard,il2DBase0StoreOutcome⟩
  | .d2base,.b,true => ⟨il2DBase0Load,il2DBase0LoadGuard,il2DBase0LoadOutcome⟩
  | .d2base,.h,false => ⟨il2DBase1Store,il2DBase1StoreGuard,il2DBase1StoreOutcome⟩
  | .d2base,.h,true => ⟨il2DBase1Load,il2DBase1LoadGuard,il2DBase1LoadOutcome⟩
  | .d2base,.s,false => ⟨il2DBase2Store,il2DBase2StoreGuard,il2DBase2StoreOutcome⟩
  | .d2base,.s,true => ⟨il2DBase2Load,il2DBase2LoadGuard,il2DBase2LoadOutcome⟩
  | .d2base,.d,false => ⟨il2DBase3Store,il2DBase3StoreGuard,il2DBase3StoreOutcome⟩
  | .d2base,.d,true => ⟨il2DBase3Load,il2DBase3LoadGuard,il2DBase3LoadOutcome⟩
  | .d2post,.b,false => ⟨il2DPost0Store,il2DPost0StoreGuard,il2DPost0StoreOutcome⟩
  | .d2post,.b,true => ⟨il2DPost0Load,il2DPost0LoadGuard,il2DPost0LoadOutcome⟩
  | .d2post,.h,false => ⟨il2DPost1Store,il2DPost1StoreGuard,il2DPost1StoreOutcome⟩
  | .d2post,.h,true => ⟨il2DPost1Load,il2DPost1LoadGuard,il2DPost1LoadOutcome⟩
  | .d2post,.s,false => ⟨il2DPost2Store,il2DPost2StoreGuard,il2DPost2StoreOutcome⟩
  | .d2post,.s,true => ⟨il2DPost2Load,il2DPost2LoadGuard,il2DPost2LoadOutcome⟩
  | .d2post,.d,false => ⟨il2DPost3Store,il2DPost3StoreGuard,il2DPost3StoreOutcome⟩
  | .d2post,.d,true => ⟨il2DPost3Load,il2DPost3LoadGuard,il2DPost3LoadOutcome⟩
  | .q2base,.b,false => ⟨il2QBase0Store,il2QBase0StoreGuard,il2QBase0StoreOutcome⟩
  | .q2base,.b,true => ⟨il2QBase0Load,il2QBase0LoadGuard,il2QBase0LoadOutcome⟩
  | .q2base,.h,false => ⟨il2QBase1Store,il2QBase1StoreGuard,il2QBase1StoreOutcome⟩
  | .q2base,.h,true => ⟨il2QBase1Load,il2QBase1LoadGuard,il2QBase1LoadOutcome⟩
  | .q2base,.s,false => ⟨il2QBase2Store,il2QBase2StoreGuard,il2QBase2StoreOutcome⟩
  | .q2base,.s,true => ⟨il2QBase2Load,il2QBase2LoadGuard,il2QBase2LoadOutcome⟩
  | .q2base,.d,false => ⟨il2QBase3Store,il2QBase3StoreGuard,il2QBase3StoreOutcome⟩
  | .q2base,.d,true => ⟨il2QBase3Load,il2QBase3LoadGuard,il2QBase3LoadOutcome⟩
  | .q2post,.b,false => ⟨il2QPost0Store,il2QPost0StoreGuard,il2QPost0StoreOutcome⟩
  | .q2post,.b,true => ⟨il2QPost0Load,il2QPost0LoadGuard,il2QPost0LoadOutcome⟩
  | .q2post,.h,false => ⟨il2QPost1Store,il2QPost1StoreGuard,il2QPost1StoreOutcome⟩
  | .q2post,.h,true => ⟨il2QPost1Load,il2QPost1LoadGuard,il2QPost1LoadOutcome⟩
  | .q2post,.s,false => ⟨il2QPost2Store,il2QPost2StoreGuard,il2QPost2StoreOutcome⟩
  | .q2post,.s,true => ⟨il2QPost2Load,il2QPost2LoadGuard,il2QPost2LoadOutcome⟩
  | .q2post,.d,false => ⟨il2QPost3Store,il2QPost3StoreGuard,il2QPost3StoreOutcome⟩
  | .q2post,.d,true => ⟨il2QPost3Load,il2QPost3LoadGuard,il2QPost3LoadOutcome⟩
  | .d3post,.b,false => ⟨il3DPost0Store,il3DPost0StoreGuard,il3DPost0StoreOutcome⟩
  | .d3post,.b,true => ⟨il3DPost0Load,il3DPost0LoadGuard,il3DPost0LoadOutcome⟩
  | .d3post,.h,false => ⟨il3DPost1Store,il3DPost1StoreGuard,il3DPost1StoreOutcome⟩
  | .d3post,.h,true => ⟨il3DPost1Load,il3DPost1LoadGuard,il3DPost1LoadOutcome⟩
  | .d3post,.s,false => ⟨il3DPost2Store,il3DPost2StoreGuard,il3DPost2StoreOutcome⟩
  | .d3post,.s,true => ⟨il3DPost2Load,il3DPost2LoadGuard,il3DPost2LoadOutcome⟩
  | .d3post,.d,false => ⟨il3DPost3Store,il3DPost3StoreGuard,il3DPost3StoreOutcome⟩
  | .d3post,.d,true => ⟨il3DPost3Load,il3DPost3LoadGuard,il3DPost3LoadOutcome⟩
  | .q3post,.b,false => ⟨il3QPost0Store,il3QPost0StoreGuard,il3QPost0StoreOutcome⟩
  | .q3post,.b,true => ⟨il3QPost0Load,il3QPost0LoadGuard,il3QPost0LoadOutcome⟩
  | .q3post,.h,false => ⟨il3QPost1Store,il3QPost1StoreGuard,il3QPost1StoreOutcome⟩
  | .q3post,.h,true => ⟨il3QPost1Load,il3QPost1LoadGuard,il3QPost1LoadOutcome⟩
  | .q3post,.s,false => ⟨il3QPost2Store,il3QPost2StoreGuard,il3QPost2StoreOutcome⟩
  | .q3post,.s,true => ⟨il3QPost2Load,il3QPost2LoadGuard,il3QPost2LoadOutcome⟩
  | .q3post,.d,false => ⟨il3QPost3Store,il3QPost3StoreGuard,il3QPost3StoreOutcome⟩
  | .q3post,.d,true => ⟨il3QPost3Load,il3QPost3LoadGuard,il3QPost3LoadOutcome⟩

def numeral (sh : Shape) (z : Element) (ld : Bool) (n m d : BitVec 5) :=
  (0x0c000000+(opcode sh).toNat*4096+(bits z).toNat*1024+(if wide sh then 0x40000000 else 0)+
      (if ld then 0x400000 else 0)+(if post sh then 0x800000 else 0)+(if post sh && !triple sh then 31*65536 else 0))+
    (if triple sh then m.toNat*65536+(n.toNat*32+d.toNat) else n.toNat*32+d.toNat)

private theorem cat (a : BitVec j) (b : BitVec k) : (a++b).toNat=a.toNat*2^k+b.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem numeric (sh : Shape) (z : Element) (ld : Bool) (n m : BitVec 5) (d : BitVec 5) :
    numeral sh z ld n m d=(word sh z ld n m d).toNat := by
  unfold word StructureOutside.word
  simp only [@cat 27 5,@cat 22 5,@cat 20 2,@cat 16 4,@cat 11 5,@cat 10 1,@cat 9 1,@cat 8 1,@cat 2 6,@cat 1 1]
  cases sh <;> cases z <;> cases ld <;> simp [numeral,wide,opcode,bits,post,triple,rm] <;> omega

theorem guard_iff (sh : Shape) (z : Element) (ld : Bool) (R : State → State → Prop) (n m : BitVec 5) (unused : BitVec 2)
    (d : BitVec 5) (s t : State) : interpret (leaf sh z ld).guard R n m unused d s t ↔ bytesAt s.arch (word sh z ld n m d) := by
  have eqn : interpret (leaf sh z ld).guard R n m unused d s t ↔
      MulFamily.byteGuard s.arch (BitVec.ofNat 32 (numeral sh z ld n m d)) := by
    cases sh <;> cases z <;> cases ld <;> rfl
  rw [eqn,numeric,BitVec.ofNat_toNat,BitVec.setWidth_eq,MulFamily.byteGuard_iff]

theorem wires (sh : Shape) (z : Element) (ld : Bool) (R : State → State → Prop) (n m : BitVec 5) (unused : BitVec 2) (d : BitVec 5) (s t : State) :
    interpret (leaf sh z ld).outcome R n m unused d s t ↔ graph sh z ld n m d s t := by
  cases sh <;> cases z <;> cases ld <;> rfl

theorem exact_original (sh : Shape) (z : Element) (ld : Bool) (R : State → State → Prop) : interpret (leaf sh z ld).original R ↔
    ∀ n m (_unused : BitVec 2) d s t, bytesAt s.arch (word sh z ld n m d) → (R s t ↔ graph sh z ld n m d s t) := by
  have shape : interpret (leaf sh z ld).original R ↔ ∀ n m unused d s t, interpret (leaf sh z ld).guard R n m unused d s t →
      (R s t ↔ interpret (leaf sh z ld).outcome R n m unused d s t) := by
    cases sh <;> cases z <;> cases ld
    · exact il2DBase0Store_structure R
    · exact il2DBase0Load_structure R
    · exact il2DBase1Store_structure R
    · exact il2DBase1Load_structure R
    · exact il2DBase2Store_structure R
    · exact il2DBase2Load_structure R
    · exact il2DBase3Store_structure R
    · exact il2DBase3Load_structure R
    · exact il2DPost0Store_structure R
    · exact il2DPost0Load_structure R
    · exact il2DPost1Store_structure R
    · exact il2DPost1Load_structure R
    · exact il2DPost2Store_structure R
    · exact il2DPost2Load_structure R
    · exact il2DPost3Store_structure R
    · exact il2DPost3Load_structure R
    · exact il2QBase0Store_structure R
    · exact il2QBase0Load_structure R
    · exact il2QBase1Store_structure R
    · exact il2QBase1Load_structure R
    · exact il2QBase2Store_structure R
    · exact il2QBase2Load_structure R
    · exact il2QBase3Store_structure R
    · exact il2QBase3Load_structure R
    · exact il2QPost0Store_structure R
    · exact il2QPost0Load_structure R
    · exact il2QPost1Store_structure R
    · exact il2QPost1Load_structure R
    · exact il2QPost2Store_structure R
    · exact il2QPost2Load_structure R
    · exact il2QPost3Store_structure R
    · exact il2QPost3Load_structure R
    · exact il3DPost0Store_structure R
    · exact il3DPost0Load_structure R
    · exact il3DPost1Store_structure R
    · exact il3DPost1Load_structure R
    · exact il3DPost2Store_structure R
    · exact il3DPost2Load_structure R
    · exact il3DPost3Store_structure R
    · exact il3DPost3Load_structure R
    · exact il3QPost0Store_structure R
    · exact il3QPost0Load_structure R
    · exact il3QPost1Store_structure R
    · exact il3QPost1Load_structure R
    · exact il3QPost2Store_structure R
    · exact il3QPost2Load_structure R
    · exact il3QPost3Store_structure R
    · exact il3QPost3Load_structure R

  constructor
  · intro org n m unused d s t img
    exact ((shape.mp org) n m unused d s t ((guard_iff ..).mpr img)).trans (wires ..)
  · intro law
    exact shape.mpr (fun n m unused d s t h => (law n m unused d s t ((guard_iff ..).mp h)).trans (wires ..).symm)

#print axioms numeric
#print axioms wires
#print axioms exact_original
end HOLBridge.Physical.Interleaved

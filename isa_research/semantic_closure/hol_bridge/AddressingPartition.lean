import MemoryReservedComparison
import RegisterGridEntries
import UnscaledEntries
import WritebackPartition

namespace HOLBridge.Physical.Addressing
open Arm64 HOLBridge.StatePorts

inductive Mode where
  | writeback | unscaled | reg | reservedImm | reservedReg | atomic
  deriving DecidableEq

def mode (index : Bool) (tag : BitVec 2) : Mode :=
  if index then if tag=0 then .atomic else if tag=2 then .reg else .reservedReg
  else if tag=0 then .unscaled else if tag=2 then .reservedImm else .writeback

def locate (r : BitVec 32) := mode (r.getLsbD 21) (r.extractLsb' 10 2)
abbrev broad (r : BitVec 32) := r &&& 0x3f000000#32=0x38000000#32

def area (q : Mode) (r : BitVec 32) : Prop := match q with
  | .writeback => WritebackPartition.domain r
  | .unscaled => Unscaled.domain r
  | .reg => RegisterGrid.domain r
  | .reservedImm => MemoryReserved.domain false r
  | .reservedReg => MemoryReserved.domain true r
  | .atomic => r &&& 0x3f200c00#32=0x38200000#32

def modeMask : Mode → BitVec 2 | .writeback | .reservedReg => 1 | _ => 3
def modeValue : Mode → BitVec 2 | .writeback | .reservedReg => 1 | .reservedImm | .reg => 2 | _ => 0
def highValue : Mode → BitVec 11 | .writeback | .unscaled | .reservedImm => 448 | _ => 449

private theorem append_eq {x z : BitVec m} {y t : BitVec n} : x++y=z++t ↔ x=z ∧ y=t := by
  constructor
  · intro e
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' n m) e,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 n) e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000
private theorem mask_test (q : Mode) : ∀ (x : BitVec 11) (z : BitVec 2),
    (x &&& 505=highValue q ∧ z &&& modeMask q=modeValue q) ↔
      x &&& 504=448 ∧ mode (x.getLsbD 0) z=q := by cases q <;> decide +kernel

theorem identified (q : Mode) (r : BitVec 32) : area q r ↔ broad r ∧ locate r=q := by
  let x := r.extractLsb' 21 11
  let i := r.extractLsb' 12 9
  let z := r.extractLsb' 10 2
  let lo := r.extractLsb' 0 10
  have rep : r=x++i++z++lo := by dsimp [x,i,z,lo]; bv_normalize
  have tag (a : BitVec 11) (b : BitVec 9) (c : BitVec 2) (d : BitVec 10) :
      locate (a++b++c++d)=mode (a.getLsbD 0) c := by
    unfold locate
    congr 1 <;> bv_normalize
  have broadAt : broad (x++i++z++lo) ↔ x &&& 504=448 := by
    change ((x++i++z++lo) &&& (504#11 ++ 0#9 ++ 0#2 ++ 0#10))=448#11++0#9++0#2++0#10 ↔ _
    simp only [@BitVec.and_append 22 10,@BitVec.and_append 20 2,@BitVec.and_append 11 9,BitVec.and_zero,@append_eq 22 10,@append_eq 20 2,@append_eq 11 9,and_true] <;> rfl
  have rawAt : area q (x++i++z++lo) ↔ x &&& 505=highValue q ∧ z &&& modeMask q=modeValue q := by
    have eqn : area q (x++i++z++lo) ↔ ((x++i++z++lo) &&& (505#11 ++ 0#9 ++ modeMask q ++ 0#10))=
        highValue q ++ 0#9 ++ modeValue q ++ 0#10 := by cases q <;> rfl
    rw [eqn]
    simp only [@BitVec.and_append 22 10,@BitVec.and_append 20 2,@BitVec.and_append 11 9,BitVec.and_zero,@append_eq 22 10,@append_eq 20 2,@append_eq 11 9,and_true] <;> rfl
  rw [rep,rawAt,broadAt,tag]
  exact mask_test q x z

abbrev hintI (r : BitVec 32) := r &&& 0xffe00c00#32=0xf8800000#32
abbrev hintR (r : BitVec 32) := r &&& 0xffe00c00#32=0xf8a00800#32
abbrev effective (r : BitVec 32) := broad r ∧ ¬area .atomic r ∧ ¬hintI r ∧ ¬hintR r

theorem effective_iff (r : BitVec 32) : effective r ↔
    broad r ∧ locate r≠.atomic ∧ ¬hintI r ∧ ¬hintR r := by
  unfold effective
  rw [identified]
  constructor
  · rintro ⟨b,na,hi,hr⟩
    exact ⟨b,fun tag => na ⟨b,tag⟩,hi,hr⟩
  · rintro ⟨b,na,hi,hr⟩
    exact ⟨b,fun ar => na ar.2,hi,hr⟩

theorem disjoint (q t : Mode) (r : BitVec 32) (a : area q r) (b : area t r) : q=t :=
  ((identified q r).mp a).2.symm.trans ((identified t r).mp b).2

#print axioms identified
#print axioms effective_iff
#print axioms disjoint
end HOLBridge.Physical.Addressing

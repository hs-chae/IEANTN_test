import RegisterGridDecode

namespace HOLBridge.MemoryReserved
open Arm64 HOLBridge.FamilyMemory

def mask (reg : Bool) : BitVec 32 := if reg then 0x3f200400 else 0x3f200c00
def value (reg : Bool) : BitVec 32 := if reg then 0x38200400 else 0x38000800
abbrev domain (reg : Bool) (r : BitVec 32) := r &&& mask reg=value reg

private theorem tag (reg : Bool) (r : BitVec 32) (h : domain reg r) :
    r.getLsbD 21=reg ∧ (if reg then (r.extractLsb' 10 2)!=2#2 else (r.extractLsb' 10 2)==2#2)=true := by
  let z := r.extractLsb' 10 2
  have rep : r=r.extractLsb' 12 20 ++ z ++ r.extractLsb' 0 10 := by dsimp [z]; bv_normalize
  have mid (a : BitVec 20) (b : BitVec 2) (c : BitVec 10) : (a++b++c).extractLsb' 10 2=b := by bv_normalize
  refine ⟨?_,?_⟩
  · have b := congrArg (fun x : BitVec 32 => x.getLsbD 21) h
    cases reg <;> simpa [mask,value,BitVec.getLsbD_and] using b
  · have frag := congrArg (BitVec.extractLsb' 10 2) h
    rw [rep] at frag
    cases reg <;> simp only [mask,value,Bool.false_eq_true,↓reduceIte] at frag ⊢
    · change ((r.extractLsb' 12 20 ++ z ++ r.extractLsb' 0 10) &&& (0x3f200#20 ++ 3#2 ++ 0#10)).extractLsb' 10 2=2#2 at frag
      simp only [BitVec.and_append,mid] at frag
      exact (by decide +kernel : ∀ a : BitVec 2, a &&& 3=2 → (a==2)=true) z frag
    · change ((r.extractLsb' 12 20 ++ z ++ r.extractLsb' 0 10) &&& (0x3f200#20 ++ 1#2 ++ 0#10)).extractLsb' 10 2=1#2 at frag
      simp only [BitVec.and_append,mid] at frag
      exact (by decide +kernel : ∀ a : BitVec 2, a &&& 1=1 → (a != 2)=true) z frag

set_option maxHeartbeats 2000000 in
theorem decode_none (reg : Bool) (r : BitVec 32) (h : domain reg r) : decode r=none := by
  have g251 : (r == 0xd503201f#32) = false := by cases reg <;> exact rejectWord _ _ _ _ h (by decide)
  have g255 : ((r &&& 0xffe0001f#32) == 0xd4000001#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g257 : ((r &&& 0xffe0001f#32) == 0xd4200000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g261 : ((r &&& 0xfffff01f#32) == 0xd503201f#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g267 : ((r &&& 0xffff0000#32) == 0x00000000#32 && r != 0#32) = false := by
    cases reg <;> rw [rejectMask _ _ _ _ _ h (by decide)] <;> rfl
  have g271 : ((r &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g275 : ((r &&& 0x1f000000#32) == 0x10000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g287 : ((r &&& 0x1f800000#32) == 0x11000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g297 : ((r &&& 0x1f800000#32) == 0x12000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g315 : ((r &&& 0x1f800000#32) == 0x12800000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g331 : ((r &&& 0x1f800000#32) == 0x13000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g350 : ((r &&& 0x7f800000#32) == 0x13800000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g363 : ((r &&& 0x7c000000#32) == 0x14000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g373 : ((r &&& 0x7e000000#32) == 0x34000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g381 : ((r &&& 0x7e000000#32) == 0x36000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g393 : ((r &&& 0xff000010#32) == 0x54000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g400 : ((r &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g410 : ((r &&& 0x1f000000#32) == 0x0a000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g424 : ((r &&& 0x1f200000#32) == 0x0b000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g441 : ((r &&& 0x1fe00000#32) == 0x0b200000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g456 : ((r &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g465 : ((r &&& 0x3fe00410#32) == 0x3a400000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g478 : ((r &&& 0x3fe00800#32) == 0x1a800000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g488 : ((r &&& 0x7fff0000#32) == 0x5ac00000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g507 : ((r &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g517 : ((r &&& 0x7fe00000#32) == 0x1ac00000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g533 : ((r &&& 0x7f000000#32) == 0x1b000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g554 : ((r &&& 0x7f800000#32) == 0x28000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g573 : ((r &&& 0x3e000000#32) == 0x28000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g613 : ((r &&& 0xffc00000#32) == 0xf9800000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g621 : ((r &&& 0xffe00c00#32) == 0xf8800000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g625 : ((r &&& 0xffe00c00#32) == 0xf8a00800#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g638 : ((r &&& 0x3f200c00#32) == 0x38200000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g658 : ((r &&& 0x3f200c00#32) == 0x19000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g668 : ((r &&& 0x3f000000#32) == 0x39000000#32) = false := by cases reg <;> exact rejectMask _ _ _ _ _ h (by decide)
  have g679 : ((r &&& 0x3f000000#32) == 0x38000000#32) = true := by cases reg <;> exact acceptMask _ _ _ _ _ h (by decide) (by decide)
  obtain ⟨bit,mt⟩ := tag reg r h
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679,bit,Bool.false_eq_true,↓reduceIte]
  cases reg
  · have eqn : r.extractLsb' 10 2=2#2 := of_decide_eq_true mt
    simp [eqn]
  · have ne : r.extractLsb' 10 2≠2#2 := by simpa using mt
    simp [ne]

#print axioms decode_none
end HOLBridge.MemoryReserved

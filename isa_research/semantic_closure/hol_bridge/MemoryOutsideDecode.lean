import NarrowMemoryDecode

namespace HOLBridge.MemoryOutside
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (rejectMask rejectWord acceptMask)

def word (wide b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) : BitVec 32 :=
  (if wide then (if b then 999#10 else 998#10) else (if b then 743#10 else 742#10)) ++ i ++ n ++ d

def op (wide b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) : Option Instr :=
  let mode := AddrMode.Offset (Reg.fromSPBits n) (ImmediateMemory.offset wide i)
  if b then none else if wide then some (.prfm d mode) else some (.ldr .W64 .W32 true (Reg.fromZRBits d) mode)

theorem fixed (wide b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    word wide b n i d &&& 0xbf800000#32=0xb9800000#32 := by
  unfold word
  change ((_ ++ i ++ n ++ d) &&& (0x2fe#10 ++ 0#12 ++ 0#5 ++ 0#5)) =
    (0x2e6#10 ++ 0#12 ++ 0#5 ++ 0#5)
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 10 12,BitVec.and_zero]
  cases wide <;> cases b <;> decide +kernel

theorem fields (wide b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    (word wide b n i d).getLsbD 30=wide ∧ (word wide b n i d).getLsbD 22=b ∧
    (word wide b n i d).extractLsb' 5 5=n ∧ (word wide b n i d).extractLsb' 10 12=i ∧
    (word wide b n i d).extractLsb' 0 5=d ∧
    (word wide b n i d).extractLsb' 30 2=(if wide then 3#2 else 2#2) ∧
    (word wide b n i d).extractLsb' 22 2=(if b then 3#2 else 2#2) := by
  cases wide <;> cases b <;> simp only [word,↓reduceIte] <;> bv_normalize

theorem complete (r : BitVec 32) : r &&& 0xbf800000#32=0xb9800000#32 ↔
    r=word (r.getLsbD 30) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 10 12) (r.extractLsb' 0 5) := by
  constructor
  · intro mask
    let agrees (j : Fin 32) := (r &&& 0xbf800000#32).getLsbD j = (0xb9800000#32).getLsbD j →
      r.getLsbD j=(word (r.getLsbD 30) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 10 12)
        (r.extractLsb' 0 5)).getLsbD j
    have bits : ∀ j : Fin 32, agrees j := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      repeat' apply And.intro
      all_goals dsimp only [agrees]; intro h; cases w : r.getLsbD 30 <;> cases b : r.getLsbD 22
      all_goals simp +decide only [word,w,b,↓reduceIte,@BitVec.getLsbD_append 27 5,
        @BitVec.getLsbD_append 22 5,@BitVec.getLsbD_append 10 12,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_and,Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Nat.reduceSub,
        Bool.true_and,Bool.false_and,decide_true] at h ⊢
      all_goals first | rfl | exact h | exact w | exact b | (change (_ && true)=_ at h; exact (Bool.and_true _).symm.trans h)
    exact BitVec.eq_of_getLsbD_eq (fun j hj => bits ⟨j,hj⟩ (congrArg (·.getLsbD j) mask))
  · intro h
    exact (congrArg (· &&& 0xbf800000#32) h).trans (fixed ..)

theorem decode_word (wide b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    decode (word wide b n i d)=op wide b n i d := by
  have g251 : ((word wide b n i d) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed wide b n i d) (by decide)
  have g255 : (((word wide b n i d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g257 : (((word wide b n i d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g261 : (((word wide b n i d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g267 : (((word wide b n i d) &&& 0xffff0000#32) == 0x00000000#32 && (word wide b n i d) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)]
    rfl
  have g271 : (((word wide b n i d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g275 : (((word wide b n i d) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g287 : (((word wide b n i d) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g297 : (((word wide b n i d) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g315 : (((word wide b n i d) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g331 : (((word wide b n i d) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g350 : (((word wide b n i d) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g363 : (((word wide b n i d) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g373 : (((word wide b n i d) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g381 : (((word wide b n i d) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g393 : (((word wide b n i d) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g400 : (((word wide b n i d) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g410 : (((word wide b n i d) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g424 : (((word wide b n i d) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g441 : (((word wide b n i d) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g456 : (((word wide b n i d) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g465 : (((word wide b n i d) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g478 : (((word wide b n i d) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g488 : (((word wide b n i d) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g507 : (((word wide b n i d) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g517 : (((word wide b n i d) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g533 : (((word wide b n i d) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g554 : (((word wide b n i d) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g573 : (((word wide b n i d) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g613 : (((word wide b n i d) &&& 0xffc00000#32) == 0xf9800000#32) = (wide && !b) := by
    unfold word
    change ((_ ++ i ++ n ++ d) &&& (1023#10 ++ 0#12 ++ 0#5 ++ 0#5) == 998#10 ++ 0#12 ++ 0#5 ++ 0#5) = _
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 10 12,BitVec.and_zero]
    cases wide <;> cases b <;> decide +kernel
  have g621 : (((word wide b n i d) &&& 0xffe00c00#32) == 0xf8800000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g625 : (((word wide b n i d) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g638 : (((word wide b n i d) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g658 : (((word wide b n i d) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed wide b n i d) (by decide)
  have g668 := acceptMask (word wide b n i d) 0xbf800000#32 0xb9800000#32 0x3f000000#32
    0x39000000#32 (fixed ..) (by decide) (by decide)
  obtain ⟨_,_,rn,imm,rd,size,op⟩ := fields wide b n i d
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668,rn,imm,rd,size,op,
    Bool.false_eq_true,↓reduceIte]
  cases wide <;> cases b <;> rfl

theorem count : 2 * 2 * 2^12 * 2^5 * 2^5 = 16777216 := by decide

#print axioms complete
#print axioms fields
#print axioms decode_word
end HOLBridge.MemoryOutside

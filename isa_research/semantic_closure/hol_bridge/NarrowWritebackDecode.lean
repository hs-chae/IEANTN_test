import WritebackDecode
import NarrowMemoryDecode

namespace HOLBridge.NarrowWriteback
open Arm64 HOLBridge.StatePorts
open FamilyMemory (acceptMask rejectMask rejectWord)

open Writeback (tag mode separate)
open NarrowMemory (size)

def high (half sign b : Bool) : BitVec 11 :=
  if half then (if sign then (if b then 966 else 964) else (if b then 962 else 960))
  else (if sign then (if b then 454 else 452) else (if b then 450 else 448))
def word (pre half sign b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : BitVec 32 :=
  high half sign b ++ i ++ tag pre ++ n ++ d
abbrev domain (r : BitVec 32) := r &&& 0xbf200400#32=0x38000400#32
def action (pre half sign b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :=
  if sign || b then Instr.ldr (if sign && !b then .W64 else .W32) (size half) sign (Reg.fromZRBits d) (mode pre n i)
  else Instr.str (size half) (Reg.fromZRBits d) (mode pre n i)

theorem fixed (p w sg b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : domain (word p w sg b n i d) := by
  change ((high w sg b ++ i ++ tag p ++ n ++ d) &&& (1529#11 ++ 0#9 ++ 1#2 ++ 0#5 ++ 0#5))=
    448#11 ++ 0#9 ++ 1#2 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,
    @BitVec.and_append 11 9,BitVec.and_zero]
  cases p <;> cases w <;> cases sg <;> cases b <;> rfl

theorem fields (pre half sign b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    (word pre half sign b n i d).getLsbD 11=pre ∧ (word pre half sign b n i d).getLsbD 30=half ∧ (word pre half sign b n i d).getLsbD 23=sign ∧
    (word pre half sign b n i d).getLsbD 22=b ∧ (word pre half sign b n i d).extractLsb' 5 5=n ∧
    (word pre half sign b n i d).extractLsb' 12 9=i ∧ (word pre half sign b n i d).extractLsb' 0 5=d ∧
    (word pre half sign b n i d).extractLsb' 30 2=(if half then 1#2 else 0#2) ∧
    (word pre half sign b n i d).extractLsb' 22 2=(if sign then (if b then 3#2 else 2#2) else (if b then 1#2 else 0#2)) ∧
    (word pre half sign b n i d).getLsbD 21=false ∧ (word pre half sign b n i d).extractLsb' 10 2=tag pre := by
  cases pre <;> cases half <;> cases sign <;> cases b <;> simp only [word,high,tag,↓reduceIte] <;> bv_normalize

private theorem append_eq {a c : BitVec p} {b d : BitVec q} : a++b=c++d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' q p) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 q) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

set_option maxRecDepth 30000 in
theorem complete (r : BitVec 32) : domain r ↔
    r=word (r.getLsbD 11) (r.getLsbD 30) (r.getLsbD 23) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 12 9) (r.extractLsb' 0 5) := by
  let x := r.extractLsb' 21 11
  let i := r.extractLsb' 12 9
  let z := r.extractLsb' 10 2
  let n := r.extractLsb' 5 5
  let d := r.extractLsb' 0 5
  have rep : r=x++i++z++n++d := by dsimp [x,i,z,n,d]; bv_normalize
  have ww : r.getLsbD 30=x.getLsbD 9 := by simp [x]
  have sg : r.getLsbD 23=x.getLsbD 2 := by simp [x]
  have bb : r.getLsbD 22=x.getLsbD 1 := by simp [x]
  have pp : r.getLsbD 11=z.getLsbD 1 := by simp [z]
  have hc : ∀ a : BitVec 11, a &&& 1529=448 ↔ a=high (a.getLsbD 9) (a.getLsbD 2) (a.getLsbD 1) := by decide +kernel
  have tc : ∀ a : BitVec 2, a &&& 1=1 ↔ a=tag (a.getLsbD 1) := by decide +kernel
  change r &&& (1529#11 ++ 0#9 ++ 1#2 ++ 0#5 ++ 0#5)=448#11 ++ 0#9 ++ 1#2 ++ 0#5 ++ 0#5 ↔
    r=high (r.getLsbD 30) (r.getLsbD 23) (r.getLsbD 22) ++ i ++ tag (r.getLsbD 11) ++ n ++ d
  rw [ww,sg,bb,pp,rep]
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 11 9,
    BitVec.and_zero,@append_eq 27 5,@append_eq 22 5,@append_eq 20 2,@append_eq 11 9,eq_self,and_true]
  exact and_congr (hc x) (tc z)

theorem decode_word (pre half sign b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    decode (word pre half sign b n i d)=if separate n d then some (action pre half sign b n i d) else none := by
  have g251 : ((word pre half sign b n i d) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g255 : (((word pre half sign b n i d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g257 : (((word pre half sign b n i d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g261 : (((word pre half sign b n i d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g267 : (((word pre half sign b n i d) &&& 0xffff0000#32) == 0x00000000#32 && (word pre half sign b n i d) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)]
    rfl
  have g271 : (((word pre half sign b n i d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g275 : (((word pre half sign b n i d) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g287 : (((word pre half sign b n i d) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g297 : (((word pre half sign b n i d) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g315 : (((word pre half sign b n i d) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g331 : (((word pre half sign b n i d) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g350 : (((word pre half sign b n i d) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g363 : (((word pre half sign b n i d) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g373 : (((word pre half sign b n i d) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g381 : (((word pre half sign b n i d) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g393 : (((word pre half sign b n i d) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g400 : (((word pre half sign b n i d) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g410 : (((word pre half sign b n i d) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g424 : (((word pre half sign b n i d) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g441 : (((word pre half sign b n i d) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g456 : (((word pre half sign b n i d) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g465 : (((word pre half sign b n i d) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g478 : (((word pre half sign b n i d) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g488 : (((word pre half sign b n i d) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g507 : (((word pre half sign b n i d) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g517 : (((word pre half sign b n i d) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g533 : (((word pre half sign b n i d) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g554 : (((word pre half sign b n i d) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g573 : (((word pre half sign b n i d) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g613 : (((word pre half sign b n i d) &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g621 : (((word pre half sign b n i d) &&& 0xffe00c00#32) == 0xf8800000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g625 : (((word pre half sign b n i d) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g638 : (((word pre half sign b n i d) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g658 : (((word pre half sign b n i d) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g668 : (((word pre half sign b n i d) &&& 0x3f000000#32) == 0x39000000#32) = false := rejectMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide)
  have g679 : (((word pre half sign b n i d) &&& 0x3f000000#32) == 0x38000000#32) = true := acceptMask _ _ _ _ _ (fixed pre half sign b n i d) (by decide) (by decide)
  obtain ⟨_,_,_,_,rn,imm,rd,size,opc,control,mt⟩ := fields pre half sign b n i d
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679,rn,imm,rd,size,opc,control,mt,Bool.false_eq_true,↓reduceIte]
  by_cases eqn : d=n <;> by_cases stack : n=31#5 <;> cases pre <;> cases half <;> cases sign <;> cases b <;>
    simp [separate,eqn,stack,tag,action,mode,mkLoadStoreInst] <;> rfl

theorem counts : 2*2*2*2*2^9*2^5*2^5=8388608 ∧ 2*2^9*2^5*2^5=1048576 ∧ 2*2^9*31=31744 := by decide

#print axioms complete
#print axioms decode_word
end HOLBridge.NarrowWriteback

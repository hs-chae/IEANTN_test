import PrefetchDecode

namespace HOLBridge.LiteralMemory
open Arm64 HOLBridge.StatePorts
open FamilyMemory (acceptMask rejectMask rejectWord)

def mid (vector : Bool) : BitVec 6 := if vector then 0x1c else 0x18
def word (vector : Bool) (k : BitVec 2) (i : BitVec 19) (d : BitVec 5) : BitVec 32 :=
  k ++ mid vector ++ i ++ d
def offset (i : BitVec 19) : BitVec 64 := (i.signExtend 64) <<< 2
abbrev domain (r : BitVec 32) := r &&& 0x3b000000#32=0x18000000#32

inductive Kind | w32 | x64 | ldrsw | prefetch | s32 | d64 | q128 | reserved
def kind (vector : Bool) (k : BitVec 2) : Kind :=
  if vector then match k.toNat with | 0 => .s32 | 1 => .d64 | 2 => .q128 | _ => .reserved
  else match k.toNat with | 0 => .w32 | 1 => .x64 | 2 => .ldrsw | _ => .prefetch

def op (action : Kind) (i : BitVec 19) (d : BitVec 5) : Option Instr :=
  match action with
  | .w32 => some (.ldrLit .W32 false (Reg.fromZRBits d) (offset i))
  | .x64 => some (.ldrLit .W64 false (Reg.fromZRBits d) (offset i))
  | .ldrsw => some (.ldrLit .W64 true (Reg.fromZRBits d) (offset i))
  | .prefetch => some (.prfmLit d (offset i))
  | .s32 => some (.ldrSimdLit .S32 d (offset i))
  | .d64 => some (.ldrSimdLit .D64 d (offset i))
  | .q128 => some (.ldrSimdLit .Q128 d (offset i))
  | .reserved => none

theorem fixed (v : Bool) (k : BitVec 2) (i : BitVec 19) (d : BitVec 5) : domain (word v k i d) := by
  change ((k ++ mid v ++ i ++ d) &&& (0#2 ++ 59#6 ++ 0#19 ++ 0#5))=0#2 ++ 24#6 ++ 0#19 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 8 19,@BitVec.and_append 2 6,BitVec.and_zero]
  cases v <;> rfl

theorem fields (v : Bool) (k : BitVec 2) (i : BitVec 19) (d : BitVec 5) :
    (word v k i d).getLsbD 26=v ∧ (word v k i d).extractLsb' 30 2=k ∧
    (word v k i d).extractLsb' 5 19=i ∧ (word v k i d).extractLsb' 0 5=d := by
  cases v <;> simp only [word,mid,↓reduceIte] <;> bv_normalize

theorem complete (r : BitVec 32) : domain r ↔
    r=word (r.getLsbD 26) (r.extractLsb' 30 2) (r.extractLsb' 5 19) (r.extractLsb' 0 5) := by
  let k := r.extractLsb' 30 2
  let m := r.extractLsb' 24 6
  let i := r.extractLsb' 5 19
  let d := r.extractLsb' 0 5
  have rep : r=k++m++i++d := by dsimp [k,m,i,d]; bv_normalize
  have vb : r.getLsbD 26=m.getLsbD 2 := by simp [m]
  have cb : ∀ x : BitVec 6, x &&& 59=24 ↔ x=mid (x.getLsbD 2) := by decide +kernel
  change r &&& (0#2 ++ 59#6 ++ 0#19 ++ 0#5)=0#2 ++ 24#6 ++ 0#19 ++ 0#5 ↔ r=k++mid (r.getLsbD 26)++i++d
  rw [vb,rep]
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 8 19,@BitVec.and_append 2 6,BitVec.and_zero,
    @BitVec.append_left_inj 27 5,@BitVec.append_left_inj 8 19,@BitVec.append_right_inj 2 6]
  exact cb m

theorem count : 2*4*2^19*2^5=134217728 ∧ 4*2^19*2^5=67108864 ∧ 2^19*2^5=16777216 := by decide

theorem decode_word (v : Bool) (k : BitVec 2) (i : BitVec 19) (d : BitVec 5) :
    decode (word v k i d)=op (kind v k) i d := by
  have g251 : ((word v k i d) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed v k i d) (by decide)
  have g255 : (((word v k i d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g257 : (((word v k i d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g261 : (((word v k i d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g267 : (((word v k i d) &&& 0xffff0000#32) == 0x00000000#32 && (word v k i d) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed v k i d) (by decide)]
    rfl
  have g271 : (((word v k i d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g275 : (((word v k i d) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g287 : (((word v k i d) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g297 : (((word v k i d) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g315 : (((word v k i d) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g331 : (((word v k i d) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g350 : (((word v k i d) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g363 : (((word v k i d) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g373 : (((word v k i d) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g381 : (((word v k i d) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g393 : (((word v k i d) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g400 : (((word v k i d) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g410 : (((word v k i d) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g424 : (((word v k i d) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g441 : (((word v k i d) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g456 : (((word v k i d) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g465 : (((word v k i d) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g478 : (((word v k i d) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g488 : (((word v k i d) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g507 : (((word v k i d) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g517 : (((word v k i d) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g533 : (((word v k i d) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g554 : (((word v k i d) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g573 : (((word v k i d) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g613 : (((word v k i d) &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g621 : (((word v k i d) &&& 0xffe00c00#32) == 0xf8800000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g625 : (((word v k i d) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g638 : (((word v k i d) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g658 : (((word v k i d) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g668 : (((word v k i d) &&& 0x3f000000#32) == 0x39000000#32) = false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have g679 : (((word v k i d) &&& 0x3f000000#32) == 0x38000000#32)=false := rejectMask _ _ _ _ _ (fixed v k i d) (by decide)
  have select (b : Bool) :
      (((word v k i d) &&& 0x3f000000#32) == (if b then 0x1c000000#32 else 0x18000000#32))=(v==b) := by
    unfold word
    change (((k ++ mid v ++ i ++ d) &&& (0#2 ++ 63#6 ++ 0#19 ++ 0#5)) == _) = _
    simp only [@BitVec.and_append 27 5,@BitVec.and_append 8 19,@BitVec.and_append 2 6,BitVec.and_zero]
    cases v <;> cases b <;> rfl
  have g720 : (((word v k i d) &&& 0x3f000000#32)==0x18000000#32)= !v := by
    cases v <;> exact select false
  have g732 : (((word v k i d) &&& 0x3f000000#32)==0x1c000000#32)=v := by
    cases v <;> exact select true
  obtain ⟨_,opsize,ofi,rd⟩ := fields v k i d
  have allk : ∀ n : BitVec 2, n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by decide +kernel
  have kk := allk k
  cases v <;> rcases kk with rfl|rfl|rfl|rfl
  all_goals simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679,g720,g732,opsize,ofi,rd,Bool.false_eq_true,↓reduceIte] <;> rfl

#print axioms fixed
#print axioms fields
#print axioms complete
#print axioms decode_word
end HOLBridge.LiteralMemory

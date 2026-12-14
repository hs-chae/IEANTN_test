import NarrowWritebackDecode
import WritebackOutsideDecode

namespace HOLBridge.Unscaled
open Arm64
open FamilyMemory (acceptMask rejectMask rejectWord)

inductive Kind where
  | narrow (half sign b : Bool)
  | wide (x b : Bool)
  | outside (x reserved : Bool)
  deriving DecidableEq

def high : Kind → BitVec 11
  | .narrow h sg b => NarrowWriteback.high h sg b
  | .wide w b => Writeback.high w b
  | .outside w b => WritebackOutside.high w b

def classify (large h sg b : Bool) := if large then (if sg then Kind.outside h b else .wide h b) else .narrow h sg b
def kind (r : BitVec 32) := classify (r.getLsbD 31) (r.getLsbD 30) (r.getLsbD 23) (r.getLsbD 22)
def word (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : BitVec 32 := high k ++ i ++ 0#2 ++ n ++ d
abbrev domain (r : BitVec 32) := r &&& 0x3f200c00#32=0x38000000#32

def mode (n : BitVec 5) (i : BitVec 9) := AddrMode.UnscaledOffset (Reg.fromSPBits n) (i.signExtend 64)
def action (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : Option Instr := match k with
  | .narrow h sg b => some (if sg || b then Instr.ldr (if sg && !b then .W64 else .W32) (NarrowMemory.size h) sg (Reg.fromZRBits d) (mode n i)
      else Instr.str (NarrowMemory.size h) (Reg.fromZRBits d) (mode n i))
  | .wide w b => some (if b then Instr.ldr (if w then .W64 else .W32) (if w then .X64 else .W32) false (Reg.fromZRBits d) (mode n i)
      else Instr.str (if w then .X64 else .W32) (Reg.fromZRBits d) (mode n i))
  | .outside w b => if b then none else if w then some (.prfm d (mode n i))
      else some (.ldr .W64 .W32 true (Reg.fromZRBits d) (mode n i))

macro "cases_enc" k:Lean.Parser.Tactic.elimTarget : tactic => `(tactic| (
  cases $k
  case' narrow h sg b => cases h <;> cases sg <;> cases b
  case' wide w b => cases w <;> cases b
  case' outside w b => cases w <;> cases b))

theorem fixed (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) : domain (word k n i d) := by
  change ((high k ++ i ++ 0#2 ++ n ++ d) &&& (505#11 ++ 0#9 ++ 3#2 ++ 0#5 ++ 0#5))=
    448#11 ++ 0#9 ++ 0#2 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 11 9,BitVec.and_zero]
  cases_enc k <;> rfl

theorem fields (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    kind (word k n i d)=k ∧ (word k n i d).extractLsb' 5 5=n ∧ (word k n i d).extractLsb' 12 9=i ∧
    (word k n i d).extractLsb' 0 5=d ∧ (word k n i d).extractLsb' 30 2=(high k).extractLsb' 9 2 ∧
    (word k n i d).extractLsb' 22 2=(high k).extractLsb' 1 2 ∧
    (word k n i d).getLsbD 21=false ∧ (word k n i d).extractLsb' 10 2=0#2 := by
  cases_enc k <;> simp only [word,kind,classify,high,NarrowWriteback.high,Writeback.high,WritebackOutside.high,↓reduceIte] <;> bv_normalize

private theorem append_eq {a c : BitVec p} {b d : BitVec q} : a++b=c++d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' q p) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 q) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

set_option maxRecDepth 30000 in
theorem complete (r : BitVec 32) : domain r ↔
    r=word (kind r) (r.extractLsb' 5 5) (r.extractLsb' 12 9) (r.extractLsb' 0 5) := by
  let x := r.extractLsb' 21 11
  let i := r.extractLsb' 12 9
  let z := r.extractLsb' 10 2
  let n := r.extractLsb' 5 5
  let d := r.extractLsb' 0 5
  have rep : r=x++i++z++n++d := by dsimp [x,i,z,n,d]; bv_normalize
  have cc : kind r=classify (x.getLsbD 10) (x.getLsbD 9) (x.getLsbD 2) (x.getLsbD 1) := by simp [kind,x]
  have hc : ∀ a : BitVec 11, a &&& 505=448 ↔ a=high (classify (a.getLsbD 10) (a.getLsbD 9) (a.getLsbD 2) (a.getLsbD 1)) := by decide +kernel
  have tc : ∀ a : BitVec 2, a &&& 3=0 ↔ a=0#2 := by decide +kernel
  change r &&& (505#11 ++ 0#9 ++ 3#2 ++ 0#5 ++ 0#5)=448#11 ++ 0#9 ++ 0#2 ++ 0#5 ++ 0#5 ↔
    r=high (kind r) ++ i ++ 0#2 ++ n ++ d
  rw [cc,rep]
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 11 9,
    BitVec.and_zero,@append_eq 27 5,@append_eq 22 5,@append_eq 20 2,@append_eq 11 9,eq_self,and_true]
  exact and_congr (hc x) (tc z)

theorem prefetch (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    ((word k n i d &&& 0xffe00c00#32)==0xf8800000#32)=decide (k=.outside true false) := by
  change (((high k ++ i ++ 0#2 ++ n ++ d) &&& (2047#11 ++ 0#9 ++ 3#2 ++ 0#5 ++ 0#5)) ==
    1988#11 ++ 0#9 ++ 0#2 ++ 0#5 ++ 0#5)=_
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 11 9,BitVec.and_zero]
  cases_enc k <;> rfl

theorem decode_word (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    decode (word k n i d)=action k n i d := by
  have g251 : ((word k n i d) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed k n i d) (by decide)
  have g255 : (((word k n i d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g257 : (((word k n i d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g261 : (((word k n i d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g267 : (((word k n i d) &&& 0xffff0000#32) == 0x00000000#32 && (word k n i d) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed k n i d) (by decide)]
    rfl
  have g271 : (((word k n i d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g275 : (((word k n i d) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g287 : (((word k n i d) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g297 : (((word k n i d) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g315 : (((word k n i d) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g331 : (((word k n i d) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g350 : (((word k n i d) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g363 : (((word k n i d) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g373 : (((word k n i d) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g381 : (((word k n i d) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g393 : (((word k n i d) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g400 : (((word k n i d) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g410 : (((word k n i d) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g424 : (((word k n i d) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g441 : (((word k n i d) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g456 : (((word k n i d) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g465 : (((word k n i d) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g478 : (((word k n i d) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g488 : (((word k n i d) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g507 : (((word k n i d) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g517 : (((word k n i d) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g533 : (((word k n i d) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g554 : (((word k n i d) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g573 : (((word k n i d) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g613 : (((word k n i d) &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g621 := prefetch k n i d
  have g625 : (((word k n i d) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g638 : (((word k n i d) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g658 : (((word k n i d) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g668 : (((word k n i d) &&& 0x3f000000#32) == 0x39000000#32) = false := rejectMask _ _ _ _ _ (fixed k n i d) (by decide)
  have g679 : (((word k n i d) &&& 0x3f000000#32) == 0x38000000#32) = true := acceptMask _ _ _ _ _ (fixed k n i d) (by decide) (by decide)
  obtain ⟨which,rn,imm,rd,size,opc,control,mt⟩ := fields k n i d
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679,rn,imm,rd,size,opc,control,mt,Bool.false_eq_true,↓reduceIte]
  clear g251 g255 g257 g261 g267 g271 g275 g287 g297 g315 g331 g350 g363 g373 g381 g393 g400 g410 g424 g441 g456 g465 g478 g488 g507 g517 g533 g554 g573 g613 g621 g625 g638 g658 g668 g679 which rn imm rd size opc control mt
  cases_enc k <;> rfl

theorem counts : 16*2^9*2^5*2^5=8388608 ∧ 8*2^19=4194304 ∧ 4*2^19=2097152 ∧ 2^19=524288 := by decide
#print axioms fields
#print axioms complete
#print axioms decode_word
end HOLBridge.Unscaled

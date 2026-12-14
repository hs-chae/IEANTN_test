import FamilyDecode

namespace HOLBridge.StructureMemory
open Arm64
open FamilyMemory (rejectMask acceptMask rejectWord)

abbrev bare (r : BitVec 32) := r &&& 0xbfbf0000#32=0x0c000000#32
abbrev post (r : BitVec 32) := r &&& 0xbfa00000#32=0x0c800000#32
abbrev domain (r : BitVec 32) := bare r ∨ post r

def action (ld q : Bool) (size : BitVec 2) (op : BitVec 4) (n : BitVec 5) (wb : Bool) (m d : BitVec 5) :=
  let one := fun regs => some (Instr.simdLdSt1Multi ld q size regs (Reg.fromSPBits n) wb m d)
  let multi := fun count => if size==3#2 && !q then none
      else some (Instr.simdLdStMulti ld q size count (Reg.fromSPBits n) wb m d)
  match op.toNat with
  | 7 => one 1 | 10 => one 2 | 6 => one 3 | 2 => one 4
  | 8 => multi 2 | 4 => multi 3 | 0 => multi 4 | _ => none

def actual (r : BitVec 32) := action (r.getLsbD 22) (r.getLsbD 30) (r.extractLsb' 10 2)
  (r.extractLsb' 12 4) (r.extractLsb' 5 5) (r.getLsbD 23) (r.extractLsb' 16 5) (r.extractLsb' 0 5)

set_option maxHeartbeats 5000000 in
theorem decode_row (r : BitVec 32) (h : domain r) : decode r=actual r := by
  have common : r &&& 0xbf200000#32=0x0c000000#32 := by
    rcases h with a|b
    · exact beq_iff_eq.mp (acceptMask _ _ _ _ _ a (by decide) (by decide))
    · exact beq_iff_eq.mp (acceptMask _ _ _ _ _ b (by decide) (by decide))
  have g251 : (r == 0xd503201f#32)=false := rejectWord _ _ _ _ common (by decide)
  have g255 : ((r &&& 0xffe0001f#32) == 0xd4000001#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g257 : ((r &&& 0xffe0001f#32) == 0xd4200000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g261 : ((r &&& 0xfffff01f#32) == 0xd503201f#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g267 : ((r &&& 0xffff0000#32) == 0x00000000#32 && r != 0#32)=false := by
    rw [rejectMask _ _ _ _ _ common (by decide)]
    rfl
  have g271 : ((r &&& 0xffffffe0#32) == 0xd50b7420#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g275 : ((r &&& 0x1f000000#32) == 0x10000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g287 : ((r &&& 0x1f800000#32) == 0x11000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g297 : ((r &&& 0x1f800000#32) == 0x12000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g315 : ((r &&& 0x1f800000#32) == 0x12800000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g331 : ((r &&& 0x1f800000#32) == 0x13000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g350 : ((r &&& 0x7f800000#32) == 0x13800000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g363 : ((r &&& 0x7c000000#32) == 0x14000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g373 : ((r &&& 0x7e000000#32) == 0x34000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g381 : ((r &&& 0x7e000000#32) == 0x36000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g393 : ((r &&& 0xff000010#32) == 0x54000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g400 : ((r &&& 0xff9ffc1f#32) == 0xd61f0000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g410 : ((r &&& 0x1f000000#32) == 0x0a000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g424 : ((r &&& 0x1f200000#32) == 0x0b000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g441 : ((r &&& 0x1fe00000#32) == 0x0b200000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g456 : ((r &&& 0x1fe0fc00#32) == 0x1a000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g465 : ((r &&& 0x3fe00410#32) == 0x3a400000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g478 : ((r &&& 0x3fe00800#32) == 0x1a800000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g488 : ((r &&& 0x7fff0000#32) == 0x5ac00000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g507 : ((r &&& 0x7fe0e000#32) == 0x1ac04000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g517 : ((r &&& 0x7fe00000#32) == 0x1ac00000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g533 : ((r &&& 0x7f000000#32) == 0x1b000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g554 : ((r &&& 0x7f800000#32) == 0x28000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g573 : ((r &&& 0x3e000000#32) == 0x28000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g613 : ((r &&& 0xffc00000#32) == 0xf9800000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g621 : ((r &&& 0xffe00c00#32) == 0xf8800000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g625 : ((r &&& 0xffe00c00#32) == 0xf8a00800#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g638 : ((r &&& 0x3f200c00#32) == 0x38200000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g658 : ((r &&& 0x3f200c00#32) == 0x19000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g668 : ((r &&& 0x3f000000#32) == 0x39000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g679 : ((r &&& 0x3f000000#32) == 0x38000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g720 : ((r &&& 0x3f000000#32) == 0x18000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g732 : ((r &&& 0x3f000000#32) == 0x1c000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g744 : ((r &&& 0x3fbffc00#32) == 0x089ffc00#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g753 : ((r &&& 0x3fff7c00#32) == 0x085f7c00#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g764 : ((r &&& 0x3fe07c00#32) == 0x08007c00#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g780 : ((r &&& 0xbfff0000#32) == 0x887f0000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g790 : ((r &&& 0xbfe00000#32) == 0x88200000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g802 : ((r &&& 0x3fa07c00#32) == 0x08a07c00#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g809 : ((r &&& 0xbfa07c00#32) == 0x08207c00#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g819 : ((r &&& 0xffd00000#32) == 0xd5100000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g826 : ((r &&& 0xfffff01f#32) == 0xd503301f#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g835 : ((r &&& 0xfffff0ff#32) == 0xd503405f#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g840 : ((r &&& 0x3f800000#32) == 0x2c000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g860 : ((r &&& 0x3e000000#32) == 0x2c000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g892 : ((r &&& 0x3f000000#32) == 0x3d000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g907 : ((r &&& 0x3f000000#32) == 0x3c000000#32)=false := rejectMask _ _ _ _ _ common (by decide)
  have g949 : (r &&& 0xbfbf0000#32 == 0x0c000000#32 || r &&& 0xbfa00000#32 == 0x0c800000#32)=true := by
    simpa only [Bool.or_eq_true,beq_iff_eq] using h
  simp only [decode,g251,g255,g257,g261,g267,g271,g275,g287,g297,g315,g331,g350,g363,g373,g381,g393,g400,g410,g424,g441,g456,g465,g478,g488,g507,g517,g533,g554,g573,g613,g621,g625,g638,g658,g668,g679,g720,g732,g744,g753,g764,g780,g790,g802,g809,g819,g826,g835,g840,g860,g892,g907,g949,Bool.false_eq_true,↓reduceIte]
  rfl

#print axioms decode_row
end HOLBridge.StructureMemory

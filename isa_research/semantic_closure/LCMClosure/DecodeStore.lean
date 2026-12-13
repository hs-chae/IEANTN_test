import LCMClosure.Store
import Std.Tactic.BVDecide
import Mathlib.Tactic.IntervalCases

namespace LCMClosure.Store
open Arm64
set_option maxHeartbeats 7000000

def word (n m t : BitVec 5) (scale : BitVec 1) : BitVec 32 :=
  0b11111000001#11 ++ m ++ 0b011#3 ++ scale ++ 0b10#2 ++ n ++ t

theorem fixed (n m t : BitVec 5) (s : BitVec 1) :
    word n m t s &&& 0xffe0ec00#32 = 0xf8206800#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> unfold word <;> bv_normalize

theorem rejectMask (w cube value mask tag : BitVec 32)
    (known : w &&& cube = value) (bad : value &&& mask ≠ tag &&& cube) :
    (w &&& mask == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := beq_iff_eq.mp h
  apply bad
  rw [←known,←eq]
  ac_rfl
theorem acceptMask (w cube value mask tag : BitVec 32)
    (known : w &&& cube = value) (sub : cube &&& mask = mask) (matchTag : value &&& mask = tag) :
    (w &&& mask == tag) = true := by
  apply beq_iff_eq.mpr
  rw [←matchTag,←known,BitVec.and_assoc,sub]

theorem rejectWord (w cube value tag : BitVec 32) (known : w &&& cube = value)
    (bad : tag &&& cube ≠ value) : (w == tag) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact bad ((beq_iff_eq.mp h) ▸ known)

/-- Every operand value, including register 31, in the pinned original decoder. -/
theorem native_decode (n m t : BitVec 5) (s : BitVec 1) :
    decode (word n m t s) = some (instruction n m t (s.getLsbD 0)) := by
  have g251 : ((word n m t s) == 0xd503201f#32) = false := rejectWord _ _ _ _ (fixed n m t s) (by decide)
  have g255 : (((word n m t s) &&& 0xffe0001f#32) == 0xd4000001#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g257 : (((word n m t s) &&& 0xffe0001f#32) == 0xd4200000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g261 : (((word n m t s) &&& 0xfffff01f#32) == 0xd503201f#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g267 : (((word n m t s) &&& 0xffff0000#32) == 0x00000000#32 && (word n m t s) != 0#32) = false := by
    rw [rejectMask _ _ _ _ _ (fixed n m t s) (by decide)]
    rfl
  have g271 : (((word n m t s) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g275 : (((word n m t s) &&& 0x1f000000#32) == 0x10000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g287 : (((word n m t s) &&& 0x1f800000#32) == 0x11000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g297 : (((word n m t s) &&& 0x1f800000#32) == 0x12000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g315 : (((word n m t s) &&& 0x1f800000#32) == 0x12800000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g331 : (((word n m t s) &&& 0x1f800000#32) == 0x13000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g350 : (((word n m t s) &&& 0x7f800000#32) == 0x13800000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g363 : (((word n m t s) &&& 0x7c000000#32) == 0x14000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g373 : (((word n m t s) &&& 0x7e000000#32) == 0x34000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g381 : (((word n m t s) &&& 0x7e000000#32) == 0x36000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g393 : (((word n m t s) &&& 0xff000010#32) == 0x54000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g400 : (((word n m t s) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g410 : (((word n m t s) &&& 0x1f000000#32) == 0x0a000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g424 : (((word n m t s) &&& 0x1f200000#32) == 0x0b000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g441 : (((word n m t s) &&& 0x1fe00000#32) == 0x0b200000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g456 : (((word n m t s) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g465 : (((word n m t s) &&& 0x3fe00410#32) == 0x3a400000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g478 : (((word n m t s) &&& 0x3fe00800#32) == 0x1a800000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g488 : (((word n m t s) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g507 : (((word n m t s) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g517 : (((word n m t s) &&& 0x7fe00000#32) == 0x1ac00000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g533 : (((word n m t s) &&& 0x7f000000#32) == 0x1b000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g554 : (((word n m t s) &&& 0x7f800000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g573 : (((word n m t s) &&& 0x3e000000#32) == 0x28000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g613 : (((word n m t s) &&& 0xffc00000#32) == 0xf9800000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g621 : (((word n m t s) &&& 0xffe00c00#32) == 0xf8800000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g625 : (((word n m t s) &&& 0xffe00c00#32) == 0xf8a00800#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g638 : (((word n m t s) &&& 0x3f200c00#32) == 0x38200000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g658 : (((word n m t s) &&& 0x3f200c00#32) == 0x19000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g668 : (((word n m t s) &&& 0x3f000000#32) == 0x39000000#32) = false := rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have g679 : (((word n m t s) &&& 0x3f000000#32) == 0x38000000#32) = true := acceptMask _ _ _ _ _ (fixed n m t s) (by decide) (by decide)
  have f36 : (word n m t s).extractLsb' 30 2 = 3#2 := by unfold word; bv_normalize
  have f37 : (word n m t s).extractLsb' 22 2 = 0#2 := by unfold word; bv_normalize
  have f38 : (word n m t s).extractLsb' 5 5 = n := by unfold word; bv_normalize
  have f39 : (word n m t s).extractLsb' 0 5 = t := by unfold word; bv_normalize
  have f40 : (word n m t s).getLsbD 21 = true := by unfold word; bv_normalize
  have f41 : (word n m t s).extractLsb' 10 2 = 2#2 := by unfold word; bv_normalize
  have f42 : (word n m t s).extractLsb' 16 5 = m := by unfold word; bv_normalize
  have f43 : (word n m t s).extractLsb' 13 3 = 3#3 := by unfold word; bv_normalize
  have f44 : (word n m t s).getLsbD 12 = s.getLsbD 0 := by unfold word; bv_normalize
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, g533, g554, g573, g613, g621, g625, g638, g658, g668, g679, f36, f37, f38, f39, f40, f41, f42, f43, f44, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem native_raw (n m t : BitVec 5) (scale : BitVec 1) (s : CpuState O V) [VmMeta V] :
    (decode (word n m t scale)).map (fun i => execInstPure i s) =
      some (if n = 31#5 ∧ s.spAligned = false then s.setStatus (.Exception "SP alignment fault")
        else if s.mem.canWrite (address s n m (scale.getLsbD 0)) 8 then
          (s.setMem (s.mem.write64 (address s n m (scale.getLsbD 0))
            (s.readReg64 (Reg.fromZRBits t)))).advancePC
        else s.setStatus (.Exception "permission fault")) := by
  rw [native_decode, Option.map_some, native]

end LCMClosure.Store

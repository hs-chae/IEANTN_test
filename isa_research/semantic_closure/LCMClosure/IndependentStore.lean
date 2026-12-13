import LCMClosure.DecodeStore
import Lean
namespace LCMClosure.Store
open Arm64
set_option maxHeartbeats 3000000

-- Refer to the original decoder's private constants, preserving its pinned implementation.
local macro "freshMask" : term => return Lean.mkIdent ((Lean.Name.num `_private.ISAIndependent.Decode 0) ++ `FreshA64.matchesBits)
local macro "freshField" : term => return Lean.mkIdent ((Lean.Name.num `_private.ISAIndependent.Decode 0) ++ `FreshA64.fld)

/-- The independent decoder deliberately excludes SP bases. This partitions the entire
    native UXTX register-offset family without restricting any other register field. -/
private theorem mask_to_bits (w mask tag : BitVec 32) :
    freshMask (.ofBitVec w) (.ofBitVec mask) (.ofBitVec tag) = ((w &&& mask) == tag) := by
  change ((UInt32.ofBitVec w &&& UInt32.ofBitVec mask) == UInt32.ofBitVec tag) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,← UInt32.toBitVec_inj]
  rfl

theorem independent_decode (n m t : BitVec 5) (s : BitVec 1) :
    FreshA64.decode (.ofBitVec (word n m t s)) =
      if n = 31#5 then none else some (.strReg t.toNat n.toNat m.toNat (s.getLsbD 0)) := by
  have maa000000 : freshMask (.ofBitVec (word n m t s)) 0xffe0fc00 0xaa000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have meb000000 : freshMask (.ofBitVec (word n m t s)) 0xffe0fc00 0xeb000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m91000000 : freshMask (.ofBitVec (word n m t s)) 0xff800000 0x91000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have md1000000 : freshMask (.ofBitVec (word n m t s)) 0xff800000 0xd1000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have mf1000000 : freshMask (.ofBitVec (word n m t s)) 0xff800000 0xf1000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m92800000 : freshMask (.ofBitVec (word n m t s)) 0xff800000 0x92800000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m52800000 : freshMask (.ofBitVec (word n m t s)) 0xffc00000 0x52800000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m9bc07c00 : freshMask (.ofBitVec (word n m t s)) 0xffe0fc00 0x9bc07c00 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m9b000000 : freshMask (.ofBitVec (word n m t s)) 0xffe08000 0x9b000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m9b008000 : freshMask (.ofBitVec (word n m t s)) 0xffe08000 0x9b008000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m9ac00800 : freshMask (.ofBitVec (word n m t s)) 0xffe0fc00 0x9ac00800 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m54000000 : freshMask (.ofBitVec (word n m t s)) 0xff000010 0x54000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have mb4000000 : freshMask (.ofBitVec (word n m t s)) 0xff000000 0xb4000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have m14000000 : freshMask (.ofBitVec (word n m t s)) 0xfc000000 0x14000000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have mf8206800 : freshMask (.ofBitVec (word n m t s)) 0xffe0ec00 0xf8206800 = true := by
    rw [mask_to_bits]
    exact (beq_iff_eq.mpr (fixed n m t s))
  have md65f0000 : freshMask (.ofBitVec (word n m t s)) 0xfffffc1f 0xd65f0000 = false := by
    rw [mask_to_bits]
    exact rejectMask _ _ _ _ _ (fixed n m t s) (by decide)
  have field0 : freshField (.ofBitVec (word n m t s)) 0 5 = t.toNat := by
    change (((word n m t s) >>> 0) &&& 31#32).toNat = _
    have e : (((word n m t s) >>> 0) &&& 31#32) = t.zeroExtend 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> unfold word <;> bv_normalize
    rw [e]
    simp; have := t.isLt; omega
  have field5 : freshField (.ofBitVec (word n m t s)) 5 5 = n.toNat := by
    change (((word n m t s) >>> 5) &&& 31#32).toNat = _
    have e : (((word n m t s) >>> 5) &&& 31#32) = n.zeroExtend 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> unfold word <;> bv_normalize
    rw [e]
    simp; have := n.isLt; omega
  have field16 : freshField (.ofBitVec (word n m t s)) 16 5 = m.toNat := by
    change (((word n m t s) >>> 16) &&& 31#32).toNat = _
    have e : (((word n m t s) >>> 16) &&& 31#32) = m.zeroExtend 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> unfold word <;> bv_normalize
    rw [e]
    simp; have := m.isLt; omega
  have field12 : freshField (.ofBitVec (word n m t s)) 12 1 = s.toNat := by
    change (((word n m t s) >>> 12) &&& 1#32).toNat = _
    have e : (((word n m t s) >>> 12) &&& 1#32) = s.zeroExtend 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> unfold word <;> bv_normalize
    rw [e]
    simp; have := s.isLt; omega
  have sp : n.toNat = 31 ↔ n = 31#5 := by constructor <;> intro h; exact BitVec.eq_of_toNat_eq h; simp [h]
  have scale : (s.toNat == 1) = s.getLsbD 0 := (by decide : ∀ x : BitVec 1, (x.toNat == 1) = x.getLsbD 0) s
  simp only [FreshA64.decode, maa000000, meb000000, m91000000, md1000000, mf1000000, m92800000, m52800000, m9bc07c00, m9b000000, m9b008000, m9ac00800, m54000000, mb4000000, m14000000, mf8206800, md65f0000, field0, field5, field16, field12, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and, bne_iff_ne, scale]
  split <;> simp_all

end LCMClosure.Store

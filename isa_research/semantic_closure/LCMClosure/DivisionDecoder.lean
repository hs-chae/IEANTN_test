import LCMClosure.UnsignedDivision
import LCMClosure.IndependentStore

namespace LCMClosure.UnsignedDivision
open Arm64 HOLBridge

theorem mask (n m d : BitVec 5) : word n m d &&& 0xffe0fc00#32 = 0x9ac00800#32 := by
  change ((_ ++ m ++ 2#6 ++ n ++ d) &&& (0x7ff#11 ++ 0#5 ++ 63#6 ++ 0#5 ++ 0#5)) =
    0x4d6#11 ++ 0#5 ++ 2#6 ++ 0#5 ++ 0#5
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 16 6,
    @BitVec.and_append 11 5,BitVec.and_zero]
  rfl

/-- No constraints on any of the three operand fields, including register 31. -/
theorem inverse (w : BitVec 32) : w &&& 0xffe0fc00#32=0x9ac00800#32 ↔
    w=word (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 0 5) := by
  constructor
  · intro fixed
    have base := Store.acceptMask _ _ _ 0x7fe00000#32 0x1ac00000#32 fixed (by decide) (by decide)
    have sf := congrArg (·.getLsbD 31) fixed
    have op := congrArg (fun x : BitVec 32 => x.extractLsb' 10 6) fixed
    have one : w.getLsbD 31 = true := by simpa [BitVec.getLsbD_and] using sf
    have two : Division.code w = 2#6 := by
      change w.extractLsb' 10 6 = _
      rw [BitVec.extractLsb'_and,show (0xffe0fc00#32).extractLsb' 10 6=BitVec.allOnes 6 by decide,
        BitVec.and_allOnes] at op
      exact op.trans (by decide)
    have eq := (Division.raw_complete w).mp (beq_iff_eq.mp base)
    rw [one,two] at eq
    exact eq
  · intro eq
    exact (congrArg (· &&& 0xffe0fc00#32) eq).trans (mask ..)

local macro "freshMask" : term => return Lean.mkIdent ((Lean.Name.num `_private.ISAIndependent.Decode 0) ++ `FreshA64.matchesBits)
local macro "freshField" : term => return Lean.mkIdent ((Lean.Name.num `_private.ISAIndependent.Decode 0) ++ `FreshA64.fld)
private theorem fresh_rule (w a b : BitVec 32) :
    freshMask (.ofBitVec w) (.ofBitVec a) (.ofBitVec b) = ((w &&& a) == b) := by
  apply Bool.eq_iff_iff.mpr
  change (UInt32.ofBitVec w &&& UInt32.ofBitVec a == UInt32.ofBitVec b) = true ↔ _
  simp only [beq_iff_eq,← UInt32.toBitVec_inj]
  rfl

theorem fresh_decode (n m d : BitVec 5) : FreshA64.decode (.ofBitVec (word n m d)) =
    some (.udiv d.toNat n.toNat m.toNat) := by
  have rejected (a b : BitVec 32) (h : 0x9ac00800#32 &&& a ≠ b &&& 0xffe0fc00#32) :
      freshMask (.ofBitVec (word n m d)) (.ofBitVec a) (.ofBitVec b)=false :=
    (fresh_rule ..).trans (Store.rejectMask _ _ _ _ _ (mask ..) h)
  have yes : freshMask (.ofBitVec (word n m d)) 0xffe0fc00 0x9ac00800=true :=
    (fresh_rule ..).trans (beq_iff_eq.mpr (mask ..))
  have raw (w : BitVec 32) (k : Nat) : ((w >>> k) &&& 31#32).toNat=(w.extractLsb' k 5).toNat := by
    change w.toNat >>> k &&& (2^5-1) = (w.toNat >>> k) % 2^5
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  obtain ⟨_,_,rn,rm,rd⟩ := Division.raw_fields true 2 n m d
  have field0 : freshField (.ofBitVec (word n m d)) 0 5=d.toNat :=
    (raw _ 0).trans (congrArg BitVec.toNat rd)
  have field5 : freshField (.ofBitVec (word n m d)) 5 5=n.toNat :=
    (raw _ 5).trans (congrArg BitVec.toNat rn)
  have field16 : freshField (.ofBitVec (word n m d)) 16 5=m.toNat :=
    (raw _ 16).trans (congrArg BitVec.toNat rm)
  have maa000000 : freshMask (.ofBitVec (word n m d)) 0xffe0fc00 0xaa000000=false := rejected 0xffe0fc00#32 0xaa000000#32 (by decide)
  have meb000000 : freshMask (.ofBitVec (word n m d)) 0xffe0fc00 0xeb000000=false := rejected 0xffe0fc00#32 0xeb000000#32 (by decide)
  have m91000000 : freshMask (.ofBitVec (word n m d)) 0xff800000 0x91000000=false := rejected 0xff800000#32 0x91000000#32 (by decide)
  have md1000000 : freshMask (.ofBitVec (word n m d)) 0xff800000 0xd1000000=false := rejected 0xff800000#32 0xd1000000#32 (by decide)
  have mf1000000 : freshMask (.ofBitVec (word n m d)) 0xff800000 0xf1000000=false := rejected 0xff800000#32 0xf1000000#32 (by decide)
  have m92800000 : freshMask (.ofBitVec (word n m d)) 0xff800000 0x92800000=false := rejected 0xff800000#32 0x92800000#32 (by decide)
  have m52800000 : freshMask (.ofBitVec (word n m d)) 0xffc00000 0x52800000=false := rejected 0xffc00000#32 0x52800000#32 (by decide)
  have m9bc07c00 : freshMask (.ofBitVec (word n m d)) 0xffe0fc00 0x9bc07c00=false := rejected 0xffe0fc00#32 0x9bc07c00#32 (by decide)
  have m9b000000 : freshMask (.ofBitVec (word n m d)) 0xffe08000 0x9b000000=false := rejected 0xffe08000#32 0x9b000000#32 (by decide)
  have m9b008000 : freshMask (.ofBitVec (word n m d)) 0xffe08000 0x9b008000=false := rejected 0xffe08000#32 0x9b008000#32 (by decide)
  simp only [FreshA64.decode,maa000000,meb000000,m91000000,md1000000,mf1000000,m92800000,m52800000,m9bc07c00,m9b000000,m9b008000,yes,field0,field5,field16,Bool.false_eq_true,↓reduceIte]
  rfl

end LCMClosure.UnsignedDivision

/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ISAIndependent
import Arm64.Trusted.ISA.Semantics
import ProofLib.BV.Flags

namespace FreshTransfer
open Arm64

variable {O V : Type}

def flags (p : PState) : FreshA64.Flags := ⟨p.n, p.z, p.c, p.v⟩
def regs (r : Arm64.RegFile) (n : Nat) : UInt64 :=
  if n < 32 then .ofBitVec (r.read (BitVec.ofNat 5 n)) else 0

def bytes (m : Mem V) (a : UInt64) : UInt8 := .ofBitVec (m.read8 a.toBitVec)

def project (d : CpuState O V) : FreshA64.State where
  pc := .ofBitVec d.pc
  sp := .ofBitVec d.sp
  flags := flags d.pstate
  regs := regs d.regs
  simd := fun n => d.vregs.read (.ofNat 5 n)
  mem := bytes d.mem

theorem regs_write (r : Arm64.RegFile) (d : BitVec 5) (v : BitVec 64) :
    regs (r.write d v) = FreshA64.writeReg (regs r) d.toNat (.ofBitVec v) := by
  funext k
  have hbound := d.isLt
  change d.toNat < 32 at hbound
  by_cases h : k = d.toNat
  · subst k
    simp [regs, Arm64.RegFile.write, Arm64.RegFile.read, FreshA64.writeReg, hbound]
  · by_cases hk : k < 32
    · have h' : BitVec.ofNat 5 k ≠ d := by
        intro he
        have hh := congrArg BitVec.toNat he
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hh
        exact h hh
      simp [regs, Arm64.RegFile.write, Arm64.RegFile.read, FreshA64.writeReg, h, h', hk]
    · simp [regs, FreshA64.writeReg, h, hk]

theorem flag_sub (x y : BitVec 64) :
    flags (AddWithCarry64 x (~~~y) true).2 =
      FreshA64.subFlags (.ofBitVec x) (.ofBitVec y) := by
  have hn := AtomSep.conditionHolds_MI_sub64 x y
  have hz := AtomSep.conditionHolds_EQ_sub64 x y
  have hc := AtomSep.conditionHolds_CS_sub64 x y
  have hl := AtomSep.conditionHolds_LT_sub64 x y
  let p := (AddWithCarry64 x (~~~y) true).2
  change p.n = (x-y).msb at hn
  change p.z = (x == y) at hz
  change p.c = decide (y ≤ x) at hc
  change (p.n != p.v) = x.slt y at hl
  change (⟨p.n,p.z,p.c,p.v⟩ : FreshA64.Flags) = _
  simp only [FreshA64.subFlags, FreshA64.negative, FreshA64.Flags.mk.injEq]
  have sign (a : BitVec 64) :
      decide (0x8000000000000000 ≤ UInt64.ofBitVec a) = a.msb := by
    rw [BitVec.msb_eq_decide]
    rfl
  change p.n = decide (0x8000000000000000 ≤ UInt64.ofBitVec (x-y)) ∧
    p.z = (UInt64.ofBitVec (x-y) == 0) ∧ p.c = decide (y ≤ x) ∧
    p.v = ((decide (0x8000000000000000 ≤ UInt64.ofBitVec x) !=
      decide (0x8000000000000000 ≤ UInt64.ofBitVec y)) &&
      (decide (0x8000000000000000 ≤ UInt64.ofBitVec x) !=
        decide (0x8000000000000000 ≤ UInt64.ofBitVec (x-y))))
  simp only [sign]
  refine ⟨hn, ?_, hc, ?_⟩
  · rw [hz]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [← UInt64.toBitVec_inj]
    change x = y ↔ x-y = 0
    constructor
    · rintro rfl
      exact BitVec.sub_self _
    · intro h
      simpa [h] using (BitVec.sub_add_cancel x y).symm
  · rw [hn] at hl
    rw [BitVec.slt_eq_decide] at hl
    simp only [BitVec.toInt_eq_msb_cond] at hl
    by_cases hx : x.msb <;> by_cases hy : y.msb <;>
      by_cases hr : (x-y).msb <;> cases hv : p.v <;> simp_all (config := {failIfUnchanged := false}) <;>
      simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, decide_eq_true_eq,
        decide_eq_false_iff_not] at * <;> (repeat' split at *) <;> omega

end FreshTransfer

/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Words

namespace FreshTransfer
open Arm64
variable {O V : Type} [VmMeta V]

/-- Original store permission is the sole data-access prerequisite. -/
def StoreOK (j : Nat) (s : CpuState O V) : Prop :=
  j = 34 → s.mem.canWrite (s.regs.read 4 + (s.regs.read 0 <<< 3)) 8 = true

private theorem reg_at (r : Arm64.RegFile) (n : Nat) (h : n < 32) :
    regs r n = UInt64.ofBitVec (r.read (.ofNat 5 n)) := by simp [regs,h]

private theorem mulHigh (x y : BitVec 64) :
    UInt64.ofBitVec (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) =
      ((x.toNat * y.toNat) >>> 64).toUInt64 := by
  apply UInt64.toNat_inj.mp
  change ((((x.setWidth 128 * y.setWidth 128) >>> 64).setWidth 64).toNat) = _
  have h : x.toNat * y.toNat < 2^128 := by
    change x.toNat * y.toNat < (2^64)*(2^64)
    exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.mod_eq_of_lt (show x.toNat < 2^128 by have := x.isLt; omega),
    Nat.mod_eq_of_lt (show y.toNat < 2^128 by have := y.isLt; omega), Nat.mod_eq_of_lt h]
  rfl

private theorem word_zero (v : BitVec 64) : UInt64.ofBitVec v = 0 ↔ v = 0 :=
  UInt64.toBitVec_inj.symm

def extra (s : CpuState O V) := (s.status, s.tpidrEl0, s.fpsr, s.dit, s.exclFails, s.os)

def AgreeAt (j : Nat) (s : CpuState O V) : Prop :=
  let t := execInstPure (dmInstr j) s
  project t = FreshA64.exec (freshInstr j) (project s) ∧ extra t = extra s ∧ t.mem.perm = s.mem.perm

macro "site_simp" : tactic => `(tactic|
  simp (disch := decide) [dmInstr, freshInstr, execInstPure, FreshA64.exec, FreshA64.eval,
    FreshA64.applyEffect, FreshA64.getX, FreshA64.getBase, FreshA64.Effect.putX,
    FreshA64.Effect.putBase, CpuState.readReg64, CpuState.readReg, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, CpuState.setPC, CpuState.setPState, CpuState.setMem,
    evalAddSub, evalLogical, shiftVal, shift64, project, reg_at, regs_write, flag_sub,
    ConditionHolds, FreshA64.condHolds, flags, evalAddrMode, extendVal, checkAddrSPAligned,
    bytes_write64, perm_write64, Mem.writeSized, mulHigh, word_zero, checkRegSPAligned, AddrMode.baseReg,
    AgreeAt, extra])

private theorem site00 (s : CpuState O V) (_h : StoreOK 0 s) : AgreeAt 0 s := by
  site_simp

private theorem site01 (s : CpuState O V) (_h : StoreOK 1 s) : AgreeAt 1 s := by
  site_simp
  exact flag_sub _ _

private theorem site02 (s : CpuState O V) (_h : StoreOK 2 s) : AgreeAt 2 s := by
  site_simp

private theorem site03 (s : CpuState O V) (_h : StoreOK 3 s) : AgreeAt 3 s := by
  site_simp
  split <;> simp_all

private theorem site04 (s : CpuState O V) (_h : StoreOK 4 s) : AgreeAt 4 s := by
  site_simp
  split <;> simp_all

private theorem site05 (s : CpuState O V) (_h : StoreOK 5 s) : AgreeAt 5 s := by
  site_simp

private theorem site06 (s : CpuState O V) (_h : StoreOK 6 s) : AgreeAt 6 s := by
  site_simp

private theorem site07 (s : CpuState O V) (_h : StoreOK 7 s) : AgreeAt 7 s := by
  site_simp

private theorem site08 (s : CpuState O V) (_h : StoreOK 8 s) : AgreeAt 8 s := by
  site_simp
  exact flag_sub (s.regs.read 9#5) 2#64

private theorem site09 (s : CpuState O V) (_h : StoreOK 9 s) : AgreeAt 9 s := by
  site_simp
  split <;> simp_all

private theorem site10 (s : CpuState O V) (_h : StoreOK 10 s) : AgreeAt 10 s := by
  site_simp
  split <;> simp_all

private theorem site11 (s : CpuState O V) (_h : StoreOK 11 s) : AgreeAt 11 s := by
  site_simp

private theorem site12 (s : CpuState O V) (_h : StoreOK 12 s) : AgreeAt 12 s := by
  site_simp
  exact flag_sub _ _

private theorem site13 (s : CpuState O V) (_h : StoreOK 13 s) : AgreeAt 13 s := by
  site_simp
  split <;> simp_all

private theorem site14 (s : CpuState O V) (_h : StoreOK 14 s) : AgreeAt 14 s := by
  site_simp

private theorem site15 (s : CpuState O V) (_h : StoreOK 15 s) : AgreeAt 15 s := by
  site_simp
  split <;> simp_all

private theorem site16 (s : CpuState O V) (_h : StoreOK 16 s) : AgreeAt 16 s := by
  site_simp
  exact flag_sub _ _

private theorem site17 (s : CpuState O V) (_h : StoreOK 17 s) : AgreeAt 17 s := by
  site_simp
  split <;> simp_all

private theorem site18 (s : CpuState O V) (_h : StoreOK 18 s) : AgreeAt 18 s := by
  site_simp
  exact flag_sub (s.regs.read 11#5) 4#64

private theorem site19 (s : CpuState O V) (_h : StoreOK 19 s) : AgreeAt 19 s := by
  site_simp
  split <;> simp_all

private theorem site20 (s : CpuState O V) (_h : StoreOK 20 s) : AgreeAt 20 s := by
  site_simp

private theorem site21 (s : CpuState O V) (_h : StoreOK 21 s) : AgreeAt 21 s := by
  site_simp
  split <;> simp_all

private theorem site22 (s : CpuState O V) (_h : StoreOK 22 s) : AgreeAt 22 s := by
  site_simp

private theorem site23 (s : CpuState O V) (_h : StoreOK 23 s) : AgreeAt 23 s := by
  site_simp
  split <;> simp_all

private theorem site24 (s : CpuState O V) (_h : StoreOK 24 s) : AgreeAt 24 s := by
  site_simp

private theorem site25 (s : CpuState O V) (_h : StoreOK 25 s) : AgreeAt 25 s := by
  site_simp
  split <;> simp_all

private theorem site26 (s : CpuState O V) (_h : StoreOK 26 s) : AgreeAt 26 s := by
  site_simp
  exact flag_sub _ _

private theorem site27 (s : CpuState O V) (_h : StoreOK 27 s) : AgreeAt 27 s := by
  site_simp
  split <;> simp_all

private theorem site28 (s : CpuState O V) (_h : StoreOK 28 s) : AgreeAt 28 s := by
  site_simp

private theorem site29 (s : CpuState O V) (_h : StoreOK 29 s) : AgreeAt 29 s := by
  site_simp

private theorem site30 (s : CpuState O V) (_h : StoreOK 30 s) : AgreeAt 30 s := by
  site_simp
  exact flag_sub _ _

private theorem site31 (s : CpuState O V) (_h : StoreOK 31 s) : AgreeAt 31 s := by
  site_simp
  split <;> simp_all

private theorem site32 (s : CpuState O V) (_h : StoreOK 32 s) : AgreeAt 32 s := by
  site_simp

private theorem site33 (s : CpuState O V) (_h : StoreOK 33 s) : AgreeAt 33 s := by
  site_simp
  exact flag_sub _ _

private theorem site34 (s : CpuState O V) (_h : StoreOK 34 s) : AgreeAt 34 s := by
  have hw : s.mem.canWrite (s.regs.read 4#5 + (s.regs.read 0#5 <<< (3 : Nat))) 8 = true := _h rfl
  site_simp
  rw [hw]
  simp [bytes_write64, perm_write64]

private theorem site35 (s : CpuState O V) (_h : StoreOK 35 s) : AgreeAt 35 s := by
  site_simp

private theorem site36 (s : CpuState O V) (_h : StoreOK 36 s) : AgreeAt 36 s := by
  site_simp
  split <;> simp_all

private theorem site37 (s : CpuState O V) (_h : StoreOK 37 s) : AgreeAt 37 s := by
  site_simp
  exact flag_sub _ _

private theorem site38 (s : CpuState O V) (_h : StoreOK 38 s) : AgreeAt 38 s := by
  site_simp

private theorem site39 (s : CpuState O V) (_h : StoreOK 39 s) : AgreeAt 39 s := by
  site_simp
  split <;> simp_all

private theorem site40 (s : CpuState O V) (_h : StoreOK 40 s) : AgreeAt 40 s := by
  site_simp

theorem agree_at (j : Fin 41) (s : CpuState O V) : StoreOK j.val s → AgreeAt j.val s := by
  have cover : ∀ i : Fin 41, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨
      i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨
      i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 ∨
      i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨
      i.val = 40 := by decide +kernel
  rcases cover j with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact site00 s
  · exact site01 s
  · exact site02 s
  · exact site03 s
  · exact site04 s
  · exact site05 s
  · exact site06 s
  · exact site07 s
  · exact site08 s
  · exact site09 s
  · exact site10 s
  · exact site11 s
  · exact site12 s
  · exact site13 s
  · exact site14 s
  · exact site15 s
  · exact site16 s
  · exact site17 s
  · exact site18 s
  · exact site19 s
  · exact site20 s
  · exact site21 s
  · exact site22 s
  · exact site23 s
  · exact site24 s
  · exact site25 s
  · exact site26 s
  · exact site27 s
  · exact site28 s
  · exact site29 s
  · exact site30 s
  · exact site31 s
  · exact site32 s
  · exact site33 s
  · exact site34 s
  · exact site35 s
  · exact site36 s
  · exact site37 s
  · exact site38 s
  · exact site39 s
  · exact site40 s

end FreshTransfer

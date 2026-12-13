/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Words

namespace FreshTransfer
open Arm64

theorem fetch_bytes {V : Type} (m : Mem V) (pc : BitVec 64) :
    m.read32 pc = (FreshA64.fetch (bytes m) (.ofBitVec pc)).toBitVec := by
  let b := fun (n : Nat) => m.read8 (pc + BitVec.ofNat 64 n)
  have concat (a b c d : BitVec 8) :
      d ++ c ++ b ++ a =
        (a.setWidth 32 ||| (b.setWidth 32 <<< 8) ||| (c.setWidth 32 <<< 16) |||
           (d.setWidth 32 <<< 24)) := by
    have h := BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or
      (w'''' := 32) (b := d) (b' := c) (b'' := b) (b''' := a)
    simp only [BitVec.setWidth_eq] at h
    rw [h]
    generalize a.setWidth 32 = v
    rw [BitVec.or_comm _ v, BitVec.or_comm (_ ||| _) (b.setWidth 32 <<< 8),
      BitVec.or_comm (d.setWidth 32 <<< (8+8+8)) (c.setWidth 32 <<< (8+8))]
    simp only [BitVec.or_assoc]
  simp only [Mem.read32, BitVec.add_zero, FreshA64.fetch, bytes]
  exact concat (m.read8 pc) (b 1) (b 2) (b 3)

theorem fetch_for_site {O V : Type} (p : CpuProgram O V) (s : CpuState O V) (j : Fin 41)
    (align : s.pc.toNat % 4 = 0) (accessible : s.mem.canExec s.pc 4 = true)
    (image : FreshA64.fetch (project s).mem (project s).pc = raw j) :
    p.fetchMem s.mem s.pc = some (dmInstr j.val) := by
  simp only [CpuProgram.fetchMem, align, accessible, Bool.not_true]
  rw [fetch_bytes]
  exact (congrArg (fun (w : UInt32) => decode w.toBitVec) image).trans (decodes j).1

end FreshTransfer

/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import ASL.MultiplyExec
import ASL.LocalValues
import ASL.Relation

namespace BinaryLCM.ASL.Multiply
open Arm64 Reference

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def sites : List Nat := [11,14,15,21,22,25]

private theorem file_11 :
    (decode (loadedWord 11).toNat).map Decoded.file = some "umulh.xml" := by decide +kernel

private theorem agreement_11 (d : Decoded) (hd : decode (loadedWord 11).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 11) (project s) = some (project (execInstPure (instruction 11) s)) := by
  have file := file_11
  rw [hd] at file
  have hf : d.file = "umulh.xml" := Option.some.inj file
  let p : Params := ⟨11,9,8,some 31,some 64,some 64,some true,none⟩
  have hp : params (Local.frozenEnv 11) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [wide_run p _ rfl rfl]
  simp [p, instruction, execInstPure, execDataProc3, CpuState.writeReg]

private theorem file_14 :
    (decode (loadedWord 14).toNat).map Decoded.file = some "madd.xml" := by decide +kernel

private theorem agreement_14 (d : Decoded) (hd : decode (loadedWord 14).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 14) (project s) = some (project (execInstPure (instruction 14) s)) := by
  have file := file_14
  rw [hd] at file
  have hf : d.file = "madd.xml" := Option.some.inj file
  let p : Params := ⟨11,8,9,some 10,some 64,some 64,none,some false⟩
  have hp : params (Local.frozenEnv 14) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [accum_run p _ 10 false rfl rfl rfl rfl]
  simp [p, instruction, execInstPure, execDataProc3, CpuState.writeReg]

private theorem file_15 :
    (decode (loadedWord 15).toNat).map Decoded.file = some "udiv.xml" := by decide +kernel

private theorem agreement_15 (d : Decoded) (hd : decode (loadedWord 15).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 15) (project s) = some (project (execInstPure (instruction 15) s)) := by
  have file := file_15
  rw [hd] at file
  have hf : d.file = "udiv.xml" := Option.some.inj file
  let p : Params := ⟨11,11,2,none,some 64,none,some true,none⟩
  have hp : params (Local.frozenEnv 15) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [divide_run p _ rfl rfl]
  simp [p, instruction, execInstPure, execDataProc2, CpuState.writeReg, CpuState.readReg]

private theorem file_21 :
    (decode (loadedWord 21).toNat).map Decoded.file = some "udiv.xml" := by decide +kernel

private theorem agreement_21 (d : Decoded) (hd : decode (loadedWord 21).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 21) (project s) = some (project (execInstPure (instruction 21) s)) := by
  have file := file_21
  rw [hd] at file
  have hf : d.file = "udiv.xml" := Option.some.inj file
  let p : Params := ⟨13,11,12,none,some 64,none,some true,none⟩
  have hp : params (Local.frozenEnv 21) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [divide_run p _ rfl rfl]
  simp [p, instruction, execInstPure, execDataProc2, CpuState.writeReg, CpuState.readReg]

private theorem file_22 :
    (decode (loadedWord 22).toNat).map Decoded.file = some "msub.xml" := by decide +kernel

private theorem agreement_22 (d : Decoded) (hd : decode (loadedWord 22).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 22) (project s) = some (project (execInstPure (instruction 22) s)) := by
  have file := file_22
  rw [hd] at file
  have hf : d.file = "msub.xml" := Option.some.inj file
  let p : Params := ⟨13,13,12,some 11,some 64,some 64,none,some true⟩
  have hp : params (Local.frozenEnv 22) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [accum_run p _ 11 true rfl rfl rfl rfl]
  simp [p, instruction, execInstPure, execDataProc3, CpuState.writeReg]

private theorem file_25 :
    (decode (loadedWord 25).toNat).map Decoded.file = some "udiv.xml" := by decide +kernel

private theorem agreement_25 (d : Decoded) (hd : decode (loadedWord 25).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv 25) (project s) = some (project (execInstPure (instruction 25) s)) := by
  have file := file_25
  rw [hd] at file
  have hf : d.file = "udiv.xml" := Option.some.inj file
  let p : Params := ⟨13,11,12,none,some 64,none,some true,none⟩
  have hp : params (Local.frozenEnv 25) = some p := by decide +kernel
  simp [exec, hf, cached, hp]
  rw [divide_run p _ rfl rfl]
  simp [p, instruction, execInstPure, execDataProc2, CpuState.writeReg, CpuState.readReg]

/-- Six actual instruction locations, five distinct instruction words. Opcode/field
    resolution and the complete source Execute determine the state including PC and frame. -/
theorem sites_agree (i : Nat) (hi : i ∈ sites) (d : Decoded) (hd : decode (loadedWord i).toNat = some d) (s : Cpu) :
    exec d (Local.frozenEnv i) (project s) = some (project (execInstPure (instruction i) s)) := by
  simp [sites] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact agreement_11 d hd s
  · exact agreement_14 d hd s
  · exact agreement_15 d hd s
  · exact agreement_21 d hd s
  · exact agreement_22 d hd s
  · exact agreement_25 d hd s

#print axioms sites_agree
end BinaryLCM.ASL.Multiply

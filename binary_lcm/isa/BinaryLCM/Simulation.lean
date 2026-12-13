import BinaryLCM.Stores
import ProofLib.BV.Flags

namespace BinaryLCM
open Arm64

/-- The ISA state agrees with all live registers, both observable condition flags,
    the routine's return address and the abstract program counter. -/
structure Represents (s : Cpu) (f : Fast) : Prop where
  running : s.status = .Running
  pc : s.pc = site f.pc
  lr : s.regs.regs 30#5 = 0x410020#64
  c : s.pstate.c = f.c
  z : s.pstate.z = f.z
  x0 : s.regs.regs 0#5 = f.x0
  x1 : s.regs.regs 1#5 = f.x1
  x2 : s.regs.regs 2#5 = f.x2
  x3 : s.regs.regs 3#5 = f.x3
  x4 : s.regs.regs 4#5 = f.x4
  x8 : s.regs.regs 8#5 = f.x8
  x9 : s.regs.regs 9#5 = f.x9
  x10 : s.regs.regs 10#5 = f.x10
  x11 : s.regs.regs 11#5 = f.x11
  x12 : s.regs.regs 12#5 = f.x12
  x13 : s.regs.regs 13#5 = f.x13

/-- Architectural state changed by the callee obeys the AAPCS64 save rules.
    The complete SIMD register file is preserved by this integer leaf. -/
structure PreservesABI (s t : Cpu) : Prop where
  sp : t.sp = s.sp
  gpr : ∀ i : BitVec 5, 19 ≤ i.toNat → t.regs.regs i = s.regs.regs i
  vregs : t.vregs = s.vregs

def applyStore (m : Ram) (w : Store) := m.write64 w.1 w.2

def Writable (m : Ram) (ev : Option Store) : Prop :=
  ∀ w ∈ ev.toList, m.canWrite w.1 8 = true

private theorem carry_sub (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y ≤ x) := AtomSep.subPState_c x y

private theorem zero_sub (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.z = (x == y) := AtomSep.subPState_z x y

private theorem add_result (x y : Word) :
    (AddWithCarry64 x y false).1 = x + y := AtomSep.AddWithCarry64_add_fst x y

private theorem sub_result (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := AtomSep.AddWithCarry64_sub_fst x y

private theorem udiv_result (x y : Word) :
    (if y == 0#64 then 0#64 else x / y) = x / y := by
  split <;> simp_all

private theorem mul_high (x y : Word) :
    (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) =
    BitVec.ofNat 64 (x.toNat * y.toNat / 2^64) := by
  apply BitVec.eq_of_toNat_eq
  have h : x.toNat * y.toNat < 2^128 := calc
    x.toNat * y.toNat ≤ (2^64 - 1) * (2^64 - 1) :=
      Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
    _ < 2^128 := by decide
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]


private def Consequences (f : Fast) (s : Cpu) : Prop :=
  let t := execInstPure (instruction f.pc) s
  Represents t f.next ∧ PreservesABI s t ∧ t.mem = f.emit.toList.foldl applyStore s.mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem carry_sub_2 (x : Word) :
    (AddWithCarry64 x 18446744073709551613#64 true).2.c = decide (2#64 ≤ x) := carry_sub x 2
private theorem zero_sub_2 (x : Word) :
    (AddWithCarry64 x 18446744073709551613#64 true).2.z = (x == 2#64) := zero_sub x 2
private theorem carry_sub_4 (x : Word) :
    (AddWithCarry64 x 18446744073709551611#64 true).2.c = decide (4#64 ≤ x) := carry_sub x 4
private theorem zero_sub_4 (x : Word) :
    (AddWithCarry64 x 18446744073709551611#64 true).2.z = (x == 4#64) := zero_sub x 4
private theorem subtract_one (x : Word) :
    (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1 := sub_result x 1

private theorem register_ne (i k : BitVec 5) (hi : 19 ≤ i.toNat) (hk : k.toNat < 19) :
    i ≠ k := fun e => (Nat.not_lt_of_ge (e ▸ hi)) hk

-- A single uniform tactic unfolds the semantics of one decoded word and compares
-- every live field, the writable-memory effect and the nonvolatile register frame.
macro "fields_at" h:ident ip:ident : tactic => `(tactic| (
  obtain ⟨hrun, hp, hlr, hc, hz, h0, h1, h2, h3, h4, h8, h9, h10, h11, h12, h13⟩ := $h
  rw [($ip)] at hp
  unfold Consequences
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals try (intro i hi
                 have n0 := register_ne i 0#5 hi (by decide)
                 have n8 := register_ne i 8#5 hi (by decide)
                 have n9 := register_ne i 9#5 hi (by decide)
                 have n10 := register_ne i 10#5 hi (by decide)
                 have n11 := register_ne i 11#5 hi (by decide)
                 have n12 := register_ne i 12#5 hi (by decide)
                 have n13 := register_ne i 13#5 hi (by decide))
  all_goals simp (config := { decide := true }) [
    Fast.next, Fast.cmp, Fast.emit, applyStore, instruction, execInstPure,
    execLogicalShift, execMoveWide, execAddSubShift, execAddSubImm, execDataProc2,
    execDataProc3, execStr, evalAddrMode, extendVal, checkAddrSPAligned,
    checkRegSPAligned, evalLogical, evalAddSub, shiftVal, shift64, ConditionHolds,
    CpuState.advancePC, CpuState.setPC, CpuState.setPState, CpuState.setMem,
    CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
    CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    RegFile.write, RegFile.read, Mem.writeSized, site, carry_sub, zero_sub, sub_result,
    add_result, mul_high, udiv_result, carry_sub_2, zero_sub_2, carry_sub_4, zero_sub_4,
    subtract_one, BitVec.add_comm, *]
  all_goals intro eq; simp [eq]
))

private theorem at_0 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 0) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_1 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 1) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_2 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 2) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_3 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 3) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_4 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 4) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.x3 = 0#64 <;> fields_at h ip

private theorem at_5 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 5) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_6 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 6) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_7 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 7) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_8 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 8) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_9 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 9) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_10 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 10) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.x8 = 0#64 <;> fields_at h ip

private theorem at_11 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 11) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_12 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 12) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_13 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 13) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.z = true <;> fields_at h ip

private theorem at_14 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 14) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_15 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 15) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_16 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 16) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_17 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 17) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_18 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 18) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_19 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 19) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_20 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 20) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_21 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 21) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_22 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 22) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_23 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 23) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.x13 = 0#64 <;> fields_at h ip

private theorem at_24 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 24) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_25 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 25) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_26 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 26) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_27 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 27) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> by_cases zero : s.z = true <;> fields_at h ip

private theorem at_28 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 28) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_29 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 29) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_30 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 30) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_31 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 31) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_32 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 32) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_33 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 33) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_34 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 34) (hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  have store := hw (s.x4 + (s.x0 <<< 3), s.x11) (by simp [Fast.emit, ip])
  fields_at h ip

private theorem at_35 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 35) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_36 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 36) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_37 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 37) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_38 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 38) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem at_39 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 39) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  by_cases branch : s.c = true <;> fields_at h ip

private theorem at_40 {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (ip : s.pc = 40) (_hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  fields_at h ip

private theorem instruction_sound {s : Fast} {cpu : Cpu} (h : Represents cpu s)
    (active : s.pc < 41) (hw : Writable cpu.mem s.emit) : Consequences s cpu := by
  have sites :
    s.pc = 0 ∨ s.pc = 1 ∨ s.pc = 2 ∨ s.pc = 3 ∨ s.pc = 4 ∨ s.pc = 5 ∨ s.pc = 6 ∨
    s.pc = 7 ∨ s.pc = 8 ∨ s.pc = 9 ∨ s.pc = 10 ∨ s.pc = 11 ∨ s.pc = 12 ∨ s.pc = 13 ∨
    s.pc = 14 ∨ s.pc = 15 ∨ s.pc = 16 ∨ s.pc = 17 ∨ s.pc = 18 ∨ s.pc = 19 ∨ s.pc = 20 ∨
    s.pc = 21 ∨ s.pc = 22 ∨ s.pc = 23 ∨ s.pc = 24 ∨ s.pc = 25 ∨ s.pc = 26 ∨ s.pc = 27 ∨
    s.pc = 28 ∨ s.pc = 29 ∨ s.pc = 30 ∨ s.pc = 31 ∨ s.pc = 32 ∨ s.pc = 33 ∨ s.pc = 34 ∨
    s.pc = 35 ∨ s.pc = 36 ∨ s.pc = 37 ∨ s.pc = 38 ∨ s.pc = 39 ∨ s.pc = 40 := by omega
  rcases sites with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact at_0 h ip hw
  · exact at_1 h ip hw
  · exact at_2 h ip hw
  · exact at_3 h ip hw
  · exact at_4 h ip hw
  · exact at_5 h ip hw
  · exact at_6 h ip hw
  · exact at_7 h ip hw
  · exact at_8 h ip hw
  · exact at_9 h ip hw
  · exact at_10 h ip hw
  · exact at_11 h ip hw
  · exact at_12 h ip hw
  · exact at_13 h ip hw
  · exact at_14 h ip hw
  · exact at_15 h ip hw
  · exact at_16 h ip hw
  · exact at_17 h ip hw
  · exact at_18 h ip hw
  · exact at_19 h ip hw
  · exact at_20 h ip hw
  · exact at_21 h ip hw
  · exact at_22 h ip hw
  · exact at_23 h ip hw
  · exact at_24 h ip hw
  · exact at_25 h ip hw
  · exact at_26 h ip hw
  · exact at_27 h ip hw
  · exact at_28 h ip hw
  · exact at_29 h ip hw
  · exact at_30 h ip hw
  · exact at_31 h ip hw
  · exact at_32 h ip hw
  · exact at_33 h ip hw
  · exact at_34 h ip hw
  · exact at_35 h ip hw
  · exact at_36 h ip hw
  · exact at_37 h ip hw
  · exact at_38 h ip hw
  · exact at_39 h ip hw
  · exact at_40 h ip hw

/-- Deterministic architectural instruction at every executable PC of this image. -/
theorem model_step {f : Fast} {s : Cpu} (active : f.pc < 41)
    (rep : Represents s f) (layout : Layout s.mem) (hw : Writable s.mem f.emit) :
    ∃ t : Cpu, Step program s t ∧ (∀ u, Step program s u → u = t) ∧
      Represents t f.next ∧ PreservesABI s t ∧
      t.mem = f.emit.toList.foldl applyStore s.mem := by
  let i : Fin 41 := ⟨f.pc, active⟩
  have fetch : program.fetchMem s.mem s.pc = some (instruction f.pc) :=
    rep.pc ▸ layout.fetch i
  have ordinary : instruction f.pc ≠ .system false 0#16 := noSvc i
  refine ⟨_, .exec rep.running fetch ordinary, ?_, instruction_sound rep active hw⟩
  intro u step
  cases step with
  | exec _ other _ => cases fetch.symm.trans other; rfl
  | exec_svc _ other _ => exact (ordinary (Option.some.inj (fetch.symm.trans other))).elim
  | halt_unmapped _ other => simp [fetch] at other
end BinaryLCM

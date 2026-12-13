import Transfer.Exec
import Std.Tactic.BVDecide

namespace LCMClosure.Store
open Arm64
variable {O V : Type} [VmMeta V]

def address (s : CpuState O V) (n m : BitVec 5) (scale : Bool) : BitVec 64 :=
  s.readReg64 (Reg.fromSPBits n) +
    (if scale then s.readReg64 (Reg.fromZRBits m) <<< 3 else s.readReg64 (Reg.fromZRBits m))

def instruction (n m t : BitVec 5) (scale : Bool) : Instr :=
  .str .X64 (Reg.fromZRBits t) (.RegOffset (Reg.fromSPBits n) (Reg.fromZRBits m)
    .UXTX (if scale then 3 else 0))

omit [VmMeta V] in
private theorem zr (s : CpuState O V) (r : BitVec 5) :
    FreshA64.getX (FreshTransfer.project s).regs r.toNat =
      UInt64.ofBitVec (s.readReg64 (Reg.fromZRBits r)) := by
  have bound : r.toNat < 32 := r.isLt
  have eq : r.toNat = 31 ↔ r = 31#5 := by constructor <;> intro h; exact BitVec.eq_of_toNat_eq h; simp [h]
  by_cases hr : r = 31#5
  · subst r; rfl
  · simp [FreshA64.getX, FreshTransfer.project, FreshTransfer.regs, Reg.fromZRBits,
      CpuState.readReg64, eq, hr, bound]

omit [VmMeta V] in
private theorem base (s : CpuState O V) (r : BitVec 5) :
    FreshA64.getBase (FreshTransfer.project s).regs (FreshTransfer.project s).sp r.toNat =
      UInt64.ofBitVec (s.readReg64 (Reg.fromSPBits r)) := by
  have bound : r.toNat < 32 := r.isLt
  have eq : r.toNat = 31 ↔ r = 31#5 := by constructor <;> intro h; exact BitVec.eq_of_toNat_eq h; simp [h]
  by_cases hr : r = 31#5
  · subst r; rfl
  · simp [FreshA64.getBase, FreshTransfer.project, FreshTransfer.regs, Reg.fromSPBits,
      CpuState.readReg64, eq, hr, bound]

omit [VmMeta V] in
theorem projected_store (s : CpuState O V) (n m t : BitVec 5) (scale : Bool) :
    (FreshA64.eval (.strReg t.toNat n.toNat m.toNat scale)
      (FreshTransfer.project s).pc (FreshTransfer.project s).regs (FreshTransfer.project s).sp
      (FreshTransfer.project s).flags).store =
      some (UInt64.ofBitVec (address s n m scale),UInt64.ofBitVec (s.readReg64 (Reg.fromZRBits t))) := by
  simp only [FreshA64.eval,base,zr]
  cases scale <;> rfl

theorem native (s : CpuState O V) (n m t : BitVec 5) (scale : Bool) :
    execInstPure (instruction n m t scale) s =
      if n = 31#5 ∧ s.spAligned = false then s.setStatus (.Exception "SP alignment fault")
      else if s.mem.canWrite (address s n m scale) 8 then
        (s.setMem (s.mem.write64 (address s n m scale) (s.readReg64 (Reg.fromZRBits t)))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  by_cases h : n = 31#5 <;> cases scale <;>
    simp [instruction, execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, Reg.fromSPBits, h, address, evalAddrMode, extendVal,
      MemWidth.bytes, Mem.writeSized] <;> split <;> simp_all <;> split <;> simp_all

theorem allowed (s : CpuState O V) (n m t : BitVec 5) (scale : Bool)
    (align : n = 31#5 → s.spAligned = true) (grant : s.mem.canWrite (address s n m scale) 8 = true) :
    FreshTransfer.project (execInstPure (instruction n m t scale) s) =
      FreshA64.exec (.strReg t.toNat n.toNat m.toNat scale) (FreshTransfer.project s) ∧
    (execInstPure (instruction n m t scale) s).mem.perm = s.mem.perm := by
  have safe : ¬ (n = 31#5 ∧ s.spAligned = false) := fun ⟨h,b⟩ => Bool.noConfusion ((align h).symm.trans b)
  rw [native]
  simp only [ite_eq_right safe,grant,ite_true]
  constructor
  · unfold FreshA64.exec
    simp only [FreshA64.eval,base,zr,FreshA64.applyEffect]
    cases scale <;> simp [address,FreshTransfer.project,CpuState.setMem,CpuState.advancePC,FreshTransfer.bytes_write64]
    all_goals rfl
  · apply FreshTransfer.perm_write64

end LCMClosure.Store

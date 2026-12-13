import Arm64.Trusted.ISA.Semantics
namespace ISACampaign.DM
open Arm64

theorem select32 (m n d : BitVec 5) (cc : BitVec 4) (s : CpuState Unit Unit) :
    execInstPure (.fpCondSelect 0 m cc n d) s =
      (s.writeVReg32 d (if ConditionHolds (CondCode.ofBits cc) s.pstate
        then s.readVReg32 n else s.readVReg32 m)).advancePC := rfl

theorem select64 (m n d : BitVec 5) (cc : BitVec 4) (s : CpuState Unit Unit) :
    execInstPure (.fpCondSelect 1 m cc n d) s =
      (s.writeVReg64 d (if ConditionHolds (CondCode.ofBits cc) s.pstate
        then s.readVReg64 n else s.readVReg64 m)).advancePC := rfl

theorem selectEncoding :
    decode 0x1e234d9b = some (.fpCondSelect 0 3 4 12 27) := by decide +kernel

theorem selectPreservesFPSR (m n d : BitVec 5) (cc : BitVec 4) (wide : Bool) (s : CpuState Unit Unit) :
    (execInstPure (.fpCondSelect (if wide then 1 else 0) m cc n d) s).fpsr = s.fpsr := by
  cases wide <;> rfl

end ISACampaign.DM

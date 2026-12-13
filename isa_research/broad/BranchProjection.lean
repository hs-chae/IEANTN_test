import BranchLaws
import DivideReturn
namespace ISACampaign.DM
open Arm64
open scoped BitVec

/-- A 28-bit HOL branch action operand represents the signed, scaled imm26 in both originals. -/
theorem branchOffset_repr (field : BitVec 26) :
    (field ++ 0#2).signExtend 64 = branchOffset field := by
  unfold branchOffset
  bv_decide

/-- HOL preincrements the fetched PC; B uses PC minus four and BL writes the preincremented link. -/
theorem branch_PC_after_fetch (p : BitVec 64) (field : BitVec 26) :
    ((p + 4) - 4) + (field ++ 0#2).signExtend 64 = p + branchOffset field := by
  rw [branchOffset_repr]
  bv_decide

/-- Actual original Lean result for the same raw fields, using the HOL-style offset convention. -/
theorem branchProjected (link : Bool) (field : BitVec 26) (s : CpuState Unit Unit) :
    (decode (branchWord link field)).map (fun i => execInstPure i s) =
      some ((if link then s.writeReg64 Reg.lr (s.pc+4) else s).setPC
        (((s.pc+4)-4)+(field ++ 0#2).signExtend 64)) := by
  rw [branch_PC_after_fetch, branchAllStates]

end ISACampaign.DM

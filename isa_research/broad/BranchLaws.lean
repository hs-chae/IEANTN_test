import Arm64.Trusted.ISA.Semantics
import Std.Tactic.BVDecide
namespace ISACampaign.DM
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def branchWord (link : Bool) (u : BitVec 26) : BitVec 32 :=
  (if link then 0b100101#6 else 0b000101#6) ++ u

def branchOffset (u : BitVec 26) : BitVec 64 := u.signExtend 64 <<< 2

theorem branchDecode (link : Bool) (u : BitVec 26) :
    decode (branchWord link u) = some (if link then .bl (branchOffset u) else .b (branchOffset u)) := by
  have g251 : ((branchWord link u) == 0xd503201f#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g255 : (((branchWord link u) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g257 : (((branchWord link u) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g261 : (((branchWord link u) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g267 : (((branchWord link u) &&& 0xffff0000#32) == 0x00000000#32 && (branchWord link u) != 0#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g271 : (((branchWord link u) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g275 : (((branchWord link u) &&& 0x1f000000#32) == 0x10000000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g287 : (((branchWord link u) &&& 0x1f800000#32) == 0x11000000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g297 : (((branchWord link u) &&& 0x1f800000#32) == 0x12000000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g315 : (((branchWord link u) &&& 0x1f800000#32) == 0x12800000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g331 : (((branchWord link u) &&& 0x1f800000#32) == 0x13000000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g350 : (((branchWord link u) &&& 0x7f800000#32) == 0x13800000#32) = false := by cases link <;> unfold branchWord <;> bv_decide
  have g363 : (((branchWord link u) &&& 0x7c000000#32) == 0x14000000#32) = true := by cases link <;> unfold branchWord <;> bv_decide
  have lo : (branchWord link u).extractLsb' 0 26 = u := by cases link <;> unfold branchWord <;> bv_decide
  have hi : (branchWord link u).getLsbD 31 = link := by cases link <;> unfold branchWord <;> bv_decide
  simp only [decode,g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, lo, hi, Bool.false_eq_true, ↓reduceIte]
  cases link <;> rfl

theorem branchAllStates (link : Bool) (u : BitVec 26) (s : CpuState Unit Unit) :
    (decode (branchWord link u)).map (fun i => execInstPure i s) =
      some ((if link then s.writeReg64 Reg.lr (s.pc + 4) else s).setPC (s.pc + branchOffset u)) := by
  rw [branchDecode]
  cases link <;> rfl

end ISACampaign.DM

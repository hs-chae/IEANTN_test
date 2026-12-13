import Arm64.Trusted.ISA.Semantics
import Std.Tactic.BVDecide
namespace ISACampaign.DM
open Arm64
set_option maxHeartbeats 3000000

def addWord (control : BitVec 3) (sh : BitVec 1) (imm : BitVec 12) (rn rd : BitVec 5) : BitVec 32 :=
  control ++ 0b100010#6 ++ sh ++ imm ++ rn ++ rd

def addFields (c : BitVec 3) (s : BitVec 1) (i : BitVec 12) (n d : BitVec 5) : Instr :=
  let op := AddSubOp.ofBits (c.getLsbD 1) (c.getLsbD 0)
  .addSubImm (RegWidth.ofBool (c.getLsbD 2)) op
    (if op.setsFlags then Reg.fromZRBits d else Reg.fromSPBits d)
    (Reg.fromSPBits n) i (s.getLsbD 0)

theorem addDecode (c : BitVec 3) (s : BitVec 1) (i : BitVec 12) (n d : BitVec 5) :
    decode (addWord c s i n d) = some (addFields c s i n d) := by
  have g251 : ((addWord c s i n d) == 0xd503201f#32) = false := by unfold addWord; bv_decide
  have g255 : (((addWord c s i n d) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by unfold addWord; bv_decide
  have g257 : (((addWord c s i n d) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by unfold addWord; bv_decide
  have g261 : (((addWord c s i n d) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by unfold addWord; bv_decide
  have g267 : (((addWord c s i n d) &&& 0xffff0000#32) == 0x00000000#32 && (addWord c s i n d) != 0#32) = false := by unfold addWord; bv_decide
  have g271 : (((addWord c s i n d) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by unfold addWord; bv_decide
  have g275 : (((addWord c s i n d) &&& 0x1f000000#32) == 0x10000000#32) = false := by unfold addWord; bv_decide
  have g287 : (((addWord c s i n d) &&& 0x1f800000#32) == 0x11000000#32) = true := by unfold addWord; bv_decide
  have field0 : (addWord c s i n d).getLsbD 31 = c.getLsbD 2 := by unfold addWord; bv_decide
  have field1 : (addWord c s i n d).getLsbD 30 = c.getLsbD 1 := by unfold addWord; bv_decide
  have field2 : (addWord c s i n d).getLsbD 29 = c.getLsbD 0 := by unfold addWord; bv_decide
  have field3 : (addWord c s i n d).getLsbD 22 = s.getLsbD 0 := by unfold addWord; bv_decide
  have field4 : (addWord c s i n d).extractLsb' 10 12 = i := by unfold addWord; bv_decide
  have field5 : (addWord c s i n d).extractLsb' 5 5 = n := by unfold addWord; bv_decide
  have field6 : (addWord c s i n d).extractLsb' 0 5 = d := by unfold addWord; bv_decide
  simp only [decode, addFields, g251, g255, g257, g261, g267, g271, g275, g287, field0, field1, field2, field3, field4, field5, field6, Bool.false_eq_true, ↓reduceIte]

/-- The raw decoder dispatch reaches the full original register and flags update for every encoding. -/
theorem addAllStates (c : BitVec 3) (sh : BitVec 1) (i : BitVec 12) (n d : BitVec 5)
    (s : CpuState Unit Unit) :
    let w := RegWidth.ofBool (c.getLsbD 2)
    let op := AddSubOp.ofBits (c.getLsbD 1) (c.getLsbD 0)
    let dest := if op.setsFlags then Reg.fromZRBits d else Reg.fromSPBits d
    let imm : BitVec 64 := if sh.getLsbD 0 then i.zeroExtend 64 <<< 12 else i.zeroExtend 64
    let (value, flags) := evalAddSub w op (s.readReg w (Reg.fromSPBits n)) imm
    let s' := s.writeReg w dest value
    (decode (addWord c sh i n d)).map (fun a => execInstPure a s) =
      some ((match flags with | some f => s'.setPState f | none => s').advancePC) := by
  rw [addDecode]
  rfl
end ISACampaign.DM

import Arm64.Trusted.ISA.Semantics
import Std.Tactic.BVDecide
namespace ISACampaign.DM
open Arm64
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def divWord (wide : Bool) (d n m : BitVec 5) : BitVec 32 :=
  BitVec.ofBool wide ++ 0b0011010110#10 ++ m ++ 2#6 ++ n ++ d

theorem divDecode (wide : Bool) (d n m : BitVec 5) :
    decode (divWord wide d n m) = some (.dataProc2 (RegWidth.ofBool wide) .UDIV
      (Reg.fromZRBits d) (Reg.fromZRBits n) (Reg.fromZRBits m)) := by
  have g251 : ((divWord wide d n m) == 0xd503201f#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g255 : (((divWord wide d n m) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g257 : (((divWord wide d n m) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g261 : (((divWord wide d n m) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g267 : (((divWord wide d n m) &&& 0xffff0000#32) == 0x00000000#32 && (divWord wide d n m) != 0#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g271 : (((divWord wide d n m) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g275 : (((divWord wide d n m) &&& 0x1f000000#32) == 0x10000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g287 : (((divWord wide d n m) &&& 0x1f800000#32) == 0x11000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g297 : (((divWord wide d n m) &&& 0x1f800000#32) == 0x12000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g315 : (((divWord wide d n m) &&& 0x1f800000#32) == 0x12800000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g331 : (((divWord wide d n m) &&& 0x1f800000#32) == 0x13000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g350 : (((divWord wide d n m) &&& 0x7f800000#32) == 0x13800000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g363 : (((divWord wide d n m) &&& 0x7c000000#32) == 0x14000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g373 : (((divWord wide d n m) &&& 0x7e000000#32) == 0x34000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g381 : (((divWord wide d n m) &&& 0x7e000000#32) == 0x36000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g393 : (((divWord wide d n m) &&& 0xff000010#32) == 0x54000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g400 : (((divWord wide d n m) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g410 : (((divWord wide d n m) &&& 0x1f000000#32) == 0x0a000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g424 : (((divWord wide d n m) &&& 0x1f200000#32) == 0x0b000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g441 : (((divWord wide d n m) &&& 0x1fe00000#32) == 0x0b200000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g456 : (((divWord wide d n m) &&& 0x1fe0fc00#32) == 0x1a000000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g465 : (((divWord wide d n m) &&& 0x3fe00410#32) == 0x3a400000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g478 : (((divWord wide d n m) &&& 0x3fe00800#32) == 0x1a800000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g488 : (((divWord wide d n m) &&& 0x7fff0000#32) == 0x5ac00000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g507 : (((divWord wide d n m) &&& 0x7fe0e000#32) == 0x1ac04000#32) = false := by cases wide <;> unfold divWord <;> bv_decide
  have g517 : (((divWord wide d n m) &&& 0x7fe00000#32) == 0x1ac00000#32) = true := by cases wide <;> unfold divWord <;> bv_decide
  have rd : (divWord wide d n m).extractLsb' 0 5 = d := by cases wide <;> unfold divWord <;> bv_decide
  have rn : (divWord wide d n m).extractLsb' 5 5 = n := by cases wide <;> unfold divWord <;> bv_decide
  have rm : (divWord wide d n m).extractLsb' 16 5 = m := by cases wide <;> unfold divWord <;> bv_decide
  have opc : (divWord wide d n m).extractLsb' 10 6 = 2#6 := by cases wide <;> unfold divWord <;> bv_decide
  have sf : (divWord wide d n m).getLsbD 31 = wide := by cases wide <;> unfold divWord <;> bv_decide
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, g410, g424, g441, g456, g465, g478, g488, g507, g517, rd, rn, rm, opc, sf, Bool.false_eq_true, ↓reduceIte]
  rfl

def retWord (n : BitVec 5) : BitVec 32 := 0x3597c0#22 ++ n ++ 0#5

theorem retDecode (n : BitVec 5) : decode (retWord n) = some (.ret (Reg.fromZRBits n)) := by
  have g251 : ((retWord n) == 0xd503201f#32) = false := by unfold retWord <;> bv_decide
  have g255 : (((retWord n) &&& 0xffe0001f#32) == 0xd4000001#32) = false := by unfold retWord <;> bv_decide
  have g257 : (((retWord n) &&& 0xffe0001f#32) == 0xd4200000#32) = false := by unfold retWord <;> bv_decide
  have g261 : (((retWord n) &&& 0xfffff01f#32) == 0xd503201f#32) = false := by unfold retWord <;> bv_decide
  have g267 : (((retWord n) &&& 0xffff0000#32) == 0x00000000#32 && (retWord n) != 0#32) = false := by unfold retWord <;> bv_decide
  have g271 : (((retWord n) &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by unfold retWord <;> bv_decide
  have g275 : (((retWord n) &&& 0x1f000000#32) == 0x10000000#32) = false := by unfold retWord <;> bv_decide
  have g287 : (((retWord n) &&& 0x1f800000#32) == 0x11000000#32) = false := by unfold retWord <;> bv_decide
  have g297 : (((retWord n) &&& 0x1f800000#32) == 0x12000000#32) = false := by unfold retWord <;> bv_decide
  have g315 : (((retWord n) &&& 0x1f800000#32) == 0x12800000#32) = false := by unfold retWord <;> bv_decide
  have g331 : (((retWord n) &&& 0x1f800000#32) == 0x13000000#32) = false := by unfold retWord <;> bv_decide
  have g350 : (((retWord n) &&& 0x7f800000#32) == 0x13800000#32) = false := by unfold retWord <;> bv_decide
  have g363 : (((retWord n) &&& 0x7c000000#32) == 0x14000000#32) = false := by unfold retWord <;> bv_decide
  have g373 : (((retWord n) &&& 0x7e000000#32) == 0x34000000#32) = false := by unfold retWord <;> bv_decide
  have g381 : (((retWord n) &&& 0x7e000000#32) == 0x36000000#32) = false := by unfold retWord <;> bv_decide
  have g393 : (((retWord n) &&& 0xff000010#32) == 0x54000000#32) = false := by unfold retWord <;> bv_decide
  have g400 : (((retWord n) &&& 0xff9ffc1f#32) == 0xd61f0000#32) = true := by unfold retWord <;> bv_decide
  have op : (retWord n).extractLsb' 21 2 = 2#2 := by unfold retWord <;> bv_decide
  have rn : (retWord n).extractLsb' 5 5 = n := by unfold retWord <;> bv_decide
  simp only [decode, g251, g255, g257, g261, g267, g271, g275, g287, g297, g315, g331, g350, g363, g373, g381, g393, g400, op, rn, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem retAllStates (n : BitVec 5) (s : CpuState Unit Unit) :
    (decode (retWord n)).map (fun i => execInstPure i s) =
      some (s.setPC (s.readReg64 (Reg.fromZRBits n))) := by
  rw [retDecode]
  rfl

theorem div64AllStates (d n m : BitVec 5) (s : CpuState Unit Unit) :
    (decode (divWord true d n m)).map (fun i => execInstPure i s) =
      some ((s.writeReg64 (Reg.fromZRBits d) (if s.readReg64 (Reg.fromZRBits m) == 0 then 0
        else s.readReg64 (Reg.fromZRBits n) / s.readReg64 (Reg.fromZRBits m))).advancePC) := by
  rw [divDecode]
  rfl

theorem div32AllStates (d n m : BitVec 5) (s : CpuState Unit Unit) :
    (decode (divWord false d n m)).map (fun i => execInstPure i s) =
      some ((s.writeReg .W32 (Reg.fromZRBits d)
        (let x := (s.readReg .W32 (Reg.fromZRBits n)).truncate 32
         let y := (s.readReg .W32 (Reg.fromZRBits m)).truncate 32
         (if y == 0 then 0 else x / y).zeroExtend 64)).advancePC) := by
  rw [divDecode]
  rfl

end ISACampaign.DM

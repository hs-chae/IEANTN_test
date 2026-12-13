import ASL.DecodeTables
import BinaryLCM.Memory

namespace BinaryLCM.ASL
open Arm64

/-- The externally pinned document projection supplies only data. -/
def decode := decodeTables Tables.children Tables.encodings Tables.page

private def field (d : Decoded) (w : Nat) (name : String) : Option (BitVec w) :=
  (BitVec.ofNat w) <$> d.get? name

private def zr (d : Decoded) (name : String) : Option Reg :=
  Reg.fromZRBits <$> field d 5 name

private def sp (d : Decoded) (name : String) : Option Reg :=
  Reg.fromSPBits <$> field d 5 name

private def offset (d : Decoded) (width : Nat) (name : String) : Option (BitVec 64) := do
  return (← field d width name).signExtend 64 <<< 2

/-- Convert the *decoded Arm fields* to the application's instruction datatype.
    This is a syntactic, fragment-specific map. In particular the register-offset
    store rejects other addressing options, and compare destinations decode as ZR. -/
def toInstr (d : Decoded) : Option Instr := do
  match d.encoding with
  | "ORR_64_log_shift" =>
    return .logicalShift .W64 .ORR (← zr d "Rd") (← zr d "Rn") (← zr d "Rm")
      (.ofBits (← field d 2 "shift")) (← d.get? "imm6")
  | "SUBS_64_addsub_shift" =>
    return .addSubShift .W64 .SUBS (← zr d "Rd") (← zr d "Rn") (← zr d "Rm")
      (.ofBits (← field d 2 "shift")) (← d.get? "imm6")
  | "B_only_condbranch" =>
    return .bCond (.ofBits (← field d 4 "cond")) (← offset d 19 "imm19")
  | "B_only_branch_imm" => return .b (← offset d 26 "imm26")
  | "CBZ_64_compbranch" => return .cbz .W64 false (← zr d "Rt") (← offset d 19 "imm19")
  | "ADD_64_addsub_imm" | "SUB_64_addsub_imm" | "SUBS_64S_addsub_imm" =>
    let sub := (← d.get? "op") == 1
    let flags := (← d.get? "S") == 1
    let rd ← (if flags then zr else sp) d "Rd"
    return .addSubImm .W64 (.ofBits sub flags) rd (← sp d "Rn") (← field d 12 "imm12")
      ((← d.get? "sh") == 1)
  | "MOVN_64_movewide" =>
    return .moveWide .W64 .MOVN (← zr d "Rd") (← field d 16 "imm16") (← d.get? "hw")
  | "MOVZ_32_movewide" =>
    return .moveWide .W32 .MOVZ (← zr d "Rd") (← field d 16 "imm16") (← d.get? "hw")
  | "UMULH_64_dp_3src" | "MADD_64A_dp_3src" | "MSUB_64A_dp_3src" =>
    let op := if d.encoding == "UMULH_64_dp_3src" then DataProc3Op.UMULH
      else if d.encoding == "MADD_64A_dp_3src" then .MADD else .MSUB
    return .dataProc3 .W64 op (← zr d "Rd") (← zr d "Rn") (← zr d "Rm") (← zr d "Ra")
  | "UDIV_64_dp_2src" =>
    return .dataProc2 .W64 .UDIV (← zr d "Rd") (← zr d "Rn") (← zr d "Rm")
  | "STR_64_ldst_regoff" =>
    guard ((← d.get? "option") == 3)
    let size ← d.get? "size"
    let scale := if (← d.get? "S") == 1 then size else 0
    return .str .X64 (← zr d "Rt") (.RegOffset (← sp d "Rn") (← zr d "Rm") .UXTX scale)
  | "RET_64R_branch_reg" => return .ret (← zr d "Rn")
  | _ => none

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem decoded_image_operands :
    ∀ i : Fin 41, (decode (loadedWord i).toNat).bind toInstr = some (instruction i) := by
  decide

theorem decoded_image_agrees (i : Fin 41) :
    (decode (loadedWord i).toNat).bind toInstr = Arm64.decode (loadedWord i) :=
  (decoded_image_operands i).trans (decodes i).symm

/-- A one-bit mutation to the first destination register invalidates its
    frozen instruction certificate while preserving the encoding family. -/
theorem first_destination_mutation :
    (decode ((loadedWord 0).toNat ^^^ 1)).bind toInstr ≠ some (instruction 0) := by decide

end BinaryLCM.ASL

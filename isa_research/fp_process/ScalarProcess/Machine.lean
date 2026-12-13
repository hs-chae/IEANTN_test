import ScalarProcess.Image
import FreshFP.DecodedScalar

namespace ScalarProcess
open FreshFP FFTCore

abbrev base : W := 0x400000
abbrev startPC : W := 0x430000
abbrev syscallPC : W := 0x430028
abbrev processSP : W := 0x701110

def initial : S :=
  ⟨startPC, (Array.replicate 32 0).set! 31 processSP,
    Array.replicate 32 0, Array.replicate 32 0, Array.replicate 640 0, 0, 0⟩

def harnessLayout : Layout := ⟨harness,0,#[]⟩

/-- 64-bit LDR register offset, option=011 (LSL), S=1; the underlying memory rule
    already implements scaled 64-bit register offsets and register-31 semantics. -/
def decodeAccess (w : Nat) : Option Instr :=
  if w &&& 0xffe0fc00 == 0xf8607800 then
    some (.mem true .x (fld w 0 5) none (fld w 5 5) (.scaled (fld w 16 5)) .offset)
  else Scalar.decodeWord w

def accessor := (Array.range 17).map fun i =>
  (Strict.read scalarProgram (base + (4*i).toUInt64) 4).bind decodeAccess

def harnessCode := table harnessLayout

def executableAccessor : { t : Array (Option Instr) // t = accessor } :=
  ⟨#[
    some (Instr.alu (Alu.subs) 31 0 (Sum.inl 16) true),
    some (Instr.jump (some 9) false 12),
    some (Instr.mov 0 31 false),
    some (Instr.ret 30),
    some (Instr.alu (Alu.sub) 31 31 (Sum.inl 176) true),
    some (Instr.mem false (Bank.x) 29 (some 30) 31 (Offset.imm 144) (Mode.offset)),
    some (Instr.mem false (Bank.x) 20 (some 19) 31 (Offset.imm 160) (Mode.offset)),
    some (Instr.alu (Alu.add) 29 31 (Sum.inl 144) true),
    some (Instr.mov 19 0 false),
    some (Instr.alu (Alu.add) 0 31 (Sum.inl 8) true),
    some (Instr.alu (Alu.add) 20 31 (Sum.inl 8) true),
    some (Instr.jump none true 28),
    some (Instr.mem true (Bank.x) 0 none 20 (Offset.scaled 19) (Mode.offset)),
    some (Instr.mem true (Bank.x) 20 (some 19) 31 (Offset.imm 160) (Mode.offset)),
    some (Instr.mem true (Bank.x) 29 (some 30) 31 (Offset.imm 144) (Mode.offset)),
    some (Instr.alu (Alu.add) 31 31 (Sum.inl 176) true),
    some (Instr.ret 30)], by decide +kernel⟩

def executableHarness : { t : Array (Option Instr) // t = harnessCode } :=
  ⟨#[
    some (Instr.wide 0 16 0),
    some (Instr.jump none true 18446744073709355004),
    some (Instr.alu (Alu.sub) 31 31 (Sum.inl 160) true),
    some (Instr.mem false (Bank.x) 0 none 31 (Offset.imm 144) (Mode.offset)),
    some (Instr.alu (Alu.add) 0 31 (Sum.inl 0) true),
    some (Instr.jump none true 18446744073709355056),
    some (Instr.wide 0 1 0),
    some (Instr.alu (Alu.add) 1 31 (Sum.inl 0) true),
    some (Instr.wide 2 136 0),
    some (Instr.wide 8 64 0),
    none,
    some (Instr.wide 0 0 0),
    some (Instr.wide 8 93 0),
    none], by decide +kernel⟩

/-- B.LS takes the branch iff carry is clear or zero is set. The accessor uses
    the original branch immediate decoder. Its remaining instructions use tickIn. -/
def step (body : Array (Option Instr)) (s : S) : Option S := do
  if s.pc >= startPC then tickIn harnessLayout executableHarness.val s
  else if s.pc >= base+0x44 then tickIn Scalar.layout body s
  else
    if s.pc.toNat % 4 != 0 then none else
    let op ← executableAccessor.val[(s.pc-base).toNat/4]?.join
    match op with
    | .jump (some 9) false off =>
      let take := s.flags &&& 2 == 0 || s.flags &&& 4 != 0
      return { s with pc := if take then s.pc+off else s.pc+4 }
    | _ => tickIn Scalar.layout executableAccessor.val s

def trace (body : Array (Option Instr)) : Nat → S → Option S
  | 0,s => some s
  | n+1,s => (step body s).bind (trace body n)

def coeffAt (s : S) (addr : W) (i : Nat) : Option W :=
  getMemIn Scalar.layout s (addr + (8*i).toUInt64)

end ScalarProcess

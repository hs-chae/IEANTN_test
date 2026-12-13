import BinaryLCM.Fast
import Arm64.Trusted.ISA.Semantics
import PrimeCoverImage

namespace BinaryLCM
open Arm64

abbrev Cpu := CpuState Unit Unit
abbrev Ram := Mem Unit
def program : CpuProgram Unit Unit := {}
def slot (i : Nat) : Word := 0x420008#64 + BitVec.ofNat 64 (8 * i)
def site (i : Nat) : Word :=
  if i = 41 then 0x410020#64 else BitVec.ofNat 64 (0x400000 + 4*i)

/-- One concrete routine environment, with mapped executable code and 512 writable words. -/
def initialMemory : Ram := Mem.ofFn
  (fun a => BitVec.ofNat 8 <| if 0x400000 ≤ a.toNat ∧ a.toNat < 0x4000a4
    then Image.bytes[a.toNat - 0x400000]?.getD 0 else 0)
  (fun a => if 0x400000 ≤ a.toNat ∧ a.toNat < 0x4000a4 then some Perm.rx
    else if 0x420008 ≤ a.toNat ∧ a.toNat < 0x421008 then some Perm.rw else none)

def loadedWord (i : Nat) : BitVec 32 := BitVec.ofNat 32 <| Image.words[i]?.getD 0

/-- Instruction table checked against the reference decoder and byte-addressed fetch below. -/
def instruction : Nat → Instr
  | 0 => .logicalShift .W64 .ORR (.gpr 0x08#5) .xzr (.gpr 0x00#5) .LSL 0
  | 1 => .addSubShift .W64 .SUBS .xzr (.gpr 0x00#5) (.gpr 0x01#5) .LSL 0
  | 2 => .logicalShift .W64 .ORR (.gpr 0x00#5) .xzr .xzr .LSL 0
  | 3 => .bCond .CS 0x0000000000000094#64
  | 4 => .cbz .W64 false (.gpr 0x03#5) 0x0000000000000090#64
  | 5 => .logicalShift .W64 .ORR (.gpr 0x00#5) .xzr .xzr .LSL 0
  | 6 => .addSubImm .W64 .ADD (.gpr 0x09#5) (.gpr 0x02#5) 0x001#12 false
  | 7 => .moveWide .W64 .MOVN (.gpr 0x0a#5) 0x0000#16 0
  | 8 => .addSubImm .W64 .SUBS .xzr (.gpr 0x09#5) 0x002#12 false
  | 9 => .bCond .CC 0x000000000000007c#64
  | 10 => .cbz .W64 false (.gpr 0x08#5) 0x0000000000000078#64
  | 11 => .dataProc3 .W64 .UMULH (.gpr 0x0b#5) (.gpr 0x09#5) (.gpr 0x08#5) .xzr
  | 12 => .addSubShift .W64 .SUBS .xzr .xzr (.gpr 0x0b#5) .LSL 0
  | 13 => .bCond .NE 0x000000000000006c#64
  | 14 => .dataProc3 .W64 .MADD (.gpr 0x0b#5) (.gpr 0x08#5) (.gpr 0x09#5) (.gpr 0x0a#5)
  | 15 => .dataProc2 .W64 .UDIV (.gpr 0x0b#5) (.gpr 0x0b#5) (.gpr 0x02#5)
  | 16 => .addSubShift .W64 .SUBS .xzr (.gpr 0x08#5) (.gpr 0x0b#5) .LSL 0
  | 17 => .bCond .CS 0x000000000000005c#64
  | 18 => .addSubImm .W64 .SUBS .xzr (.gpr 0x0b#5) 0x004#12 false
  | 19 => .bCond .CC 0x0000000000000038#64
  | 20 => .moveWide .W32 .MOVZ (.gpr 0x0c#5) 0x0002#16 0
  | 21 => .dataProc2 .W64 .UDIV (.gpr 0x0d#5) (.gpr 0x0b#5) (.gpr 0x0c#5)
  | 22 => .dataProc3 .W64 .MSUB (.gpr 0x0d#5) (.gpr 0x0d#5) (.gpr 0x0c#5) (.gpr 0x0b#5)
  | 23 => .cbz .W64 false (.gpr 0x0d#5) 0x0000000000000018#64
  | 24 => .addSubImm .W64 .ADD (.gpr 0x0c#5) (.gpr 0x0c#5) 0x001#12 false
  | 25 => .dataProc2 .W64 .UDIV (.gpr 0x0d#5) (.gpr 0x0b#5) (.gpr 0x0c#5)
  | 26 => .addSubShift .W64 .SUBS .xzr (.gpr 0x0c#5) (.gpr 0x0d#5) .LSL 0
  | 27 => .bCond .LS 0xffffffffffffffe8#64
  | 28 => .b 0x0000000000000014#64
  | 29 => .addSubImm .W64 .SUB (.gpr 0x0b#5) (.gpr 0x0b#5) 0x001#12 false
  | 30 => .addSubShift .W64 .SUBS .xzr (.gpr 0x08#5) (.gpr 0x0b#5) .LSL 0
  | 31 => .bCond .CC 0xffffffffffffffcc#64
  | 32 => .b 0x0000000000000020#64
  | 33 => .addSubShift .W64 .SUBS .xzr (.gpr 0x0b#5) (.gpr 0x01#5) .LSL 0
  | 34 => .str .X64 (.gpr 0x0b#5) (.RegOffset (.gpr 0x04#5) (.gpr 0x00#5) .UXTX 3)
  | 35 => .addSubImm .W64 .ADD (.gpr 0x00#5) (.gpr 0x00#5) 0x001#12 false
  | 36 => .bCond .CS 0x0000000000000010#64
  | 37 => .addSubShift .W64 .SUBS .xzr (.gpr 0x00#5) (.gpr 0x03#5) .LSL 0
  | 38 => .logicalShift .W64 .ORR (.gpr 0x08#5) .xzr (.gpr 0x0b#5) .LSL 0
  | 39 => .bCond .CC 0xffffffffffffff84#64
  | 40 => .ret (.gpr 0x1e#5)
  | _ => .nop

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem decodes : ∀ i : Fin 41, decode (loadedWord i) = some (instruction i) := by decide
theorem initial_fetch : ∀ i : Fin 41,
    program.fetchMem initialMemory (site i) = some (instruction i) := by decide
theorem noSvc : ∀ i : Fin 41, instruction i ≠ .system false 0#16 := by decide
theorem initial_writable : ∀ i : Fin 512, initialMemory.canWrite (slot i) 8 = true := by decide

end BinaryLCM

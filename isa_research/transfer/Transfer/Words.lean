/-
Copyright (c) 2026 the IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Transfer.Memory

namespace FreshTransfer
open Arm64

def dmInstr : Nat → Instr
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

def freshInstr : Nat → FreshA64.Instr
  | 0 => .orr 8 31 0
  | 1 => .subsReg 31 0 1
  | 2 => .orr 0 31 31
  | 3 => .bCond 2 148
  | 4 => .cbz 3 144
  | 5 => .orr 0 31 31
  | 6 => .addImm 9 2 1
  | 7 => .movWide 10 18446744073709551615
  | 8 => .subsImm 31 9 2
  | 9 => .bCond 3 124
  | 10 => .cbz 8 120
  | 11 => .umulh 11 9 8
  | 12 => .subsReg 31 31 11
  | 13 => .bCond 1 108
  | 14 => .madd 11 8 9 10
  | 15 => .udiv 11 11 2
  | 16 => .subsReg 31 8 11
  | 17 => .bCond 2 92
  | 18 => .subsImm 31 11 4
  | 19 => .bCond 3 56
  | 20 => .movWide 12 2
  | 21 => .udiv 13 11 12
  | 22 => .msub 13 13 12 11
  | 23 => .cbz 13 24
  | 24 => .addImm 12 12 1
  | 25 => .udiv 13 11 12
  | 26 => .subsReg 31 12 13
  | 27 => .bCond 9 18446744073709551592
  | 28 => .b 20
  | 29 => .subImm 11 11 1
  | 30 => .subsReg 31 8 11
  | 31 => .bCond 3 18446744073709551564
  | 32 => .b 32
  | 33 => .subsReg 31 11 1
  | 34 => .strReg 11 4 0 true
  | 35 => .addImm 0 0 1
  | 36 => .bCond 2 16
  | 37 => .subsReg 31 0 3
  | 38 => .orr 8 31 11
  | 39 => .bCond 3 18446744073709551492
  | 40 => .ret 30
  | _ => .ret 30

def raw (j : Fin 41) : UInt32 := FreshA64.producerWords[j.val]?.getD 0

set_option maxRecDepth 65000 in
theorem decodes : ∀ j : Fin 41,
    Arm64.decode (raw j).toBitVec = some (dmInstr j.val) ∧
    FreshA64.decode (raw j) = some (freshInstr j.val) ∧
    dmInstr j.val ≠ .system false 0#16 := by decide +kernel

end FreshTransfer

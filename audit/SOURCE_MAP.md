# Source map for the independent A64 normal execution slice

The ELF SHA-256 is `00aa604ff00cb0f45ec7750281815900c9a4e76a9cbff04f5b35e93d402a1e1e`.
The December 2019 Arm A64 v8.6-A XML archive SHA-256 is
`723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65`.
The Lean release is 4.34.0-rc2, commit 6a10ac8c22beadecabdbb0919c2b50214762f91d.

`words.csv` maps each of the 41 addresses to its ELF word, matching XML diagram
and normalized operands. `xml-sha256.txt` identifies the exact source files.
The generator parses ELF64LE program headers and the XML diagram boxes independently
of the handwritten Lean mask decoder. Each word must match exactly one of the 16
selected diagrams. The parser checks the used widths and encoding restrictions
before translating the fields. Both derivations were written by the same agent.

| XML diagrams | Meaning implemented in Decode.lean and Semantics.lean |
|---|---|
| orr_log_shift, subs_addsub_shift | X registers, LSL by zero. ORR uses the union of the operands’ bits. SUBS writes the difference modulo 2^64 and updates the four condition flags. X31 supplies zero and discards register writes. |
| add_addsub_imm, sub_addsub_imm, subs_addsub_imm | 12-bit unsigned immediate optionally shifted by 12. Source 31 selects SP. A destination 31 writes SP in the two non-flag forms and discards the result in the flag-setting form. |
| movn, movz | MOVN X complements a 16-bit halfword placed into a zeroed 64-bit value. MOVZ W accepts the two available 32-bit halfword positions and zero-extends to X. |
| madd, msub, umulh | Low 64 bits of addend plus or minus the product. UMULH extracts the high 64 bits from an unbounded product of unsigned operands. The canonical UMULH Ra bits are required. |
| udiv | Unsigned integer quotient, including the zero divisor result of zero. |
| b_cond, cbz, b_uncond | Signed scaled imm19 or imm26 added to the address of the instruction. The sequential PC advances by four. Conditional branches use all four flag bits, CBZ uses the zero-test of its X operand. |
| str_reg_gen | 64-bit datum. UXTX/LSL offset can shift by zero or three. Only a general register base is decoded for this slice. Eight little-endian bytes update the architectural memory. |
| ret | PC takes the X operand. The LR encoding in the image selects X30. |

Relevant `shared_pseudocode.xml` entries inspected include AArch64 X, SP, PC,
ShiftReg, ExtendReg, CheckSPAlignment, AArch64.CheckPCAlignment, AArch64.CheckAlignment,
Mem, AArch64.MemSingle, AArch64.TranslateAddress, AArch64.FullTranslate,
AArch64.CheckPermission and the shared AddWithCarry, SignExtend, ConditionHolds,
BranchTo, AArch64.BranchAddr, BigEndian, ThisInstrAddr and NextInstrAddr.
The flags theorem proves for every operand pair that the optimized subtraction
implementation agrees with addition of the complemented second operand and one,
using unbounded unsigned and signed sums.

## Architectural boundary

The ordinary-success profile has one PE, stable identity mapping, 48-bit physical
addresses, EL0 under EL1, untagged addresses and little-endian normal data and
instructions. Four fetched bytes and eight stored bytes share one address space.
`stepIn` checks instruction alignment, the complete accessible fetch and store
spans, and optional data alignment. `read64In` checks read permissions.
Permissions are results of the fixed translation configuration. Page-table walks,
TLBs, caches, timings, precise exception entry, interrupts, self-modifying code
synchronization, MTE and higher exception-level execution have no model here.
The partial transition returns none on unsupported instructions or failed checks.
`step` and `runTo` expose normal execution without the permission checks.
`runToIn` observes the first stop PC before fetching again. The represented data
state includes scalar registers, SP, NZCV, 128-bit SIMD registers and all memory
bytes. FP control/status, debug state and remaining system registers are outside
this representation. Step application carries the whole SIMD register map without
writing it. The static source map and normal-path specialization are human-audited
correspondence. They do not mechanically prove refinement of the entire Arm ASL.

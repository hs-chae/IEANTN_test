# Comparison interfaces

The primary join key is the raw four-byte little-endian word and initial architectural projection. No model consumes another model’s decoded operands. The original HOL arm relation is a set of successors. NONE has no successor; ASSIGNS entirety admits every successor. The original Lean model returns an AST or none and executes deterministically on the tested domain. A running successor, tagged exception, halted result, decode refusal and missing projection have separate records.

## State relation

Both systems use 64-bit PC and SP, 31 GPRs with positions 0 through 30, 32 128-bit vector registers and four architectural flags. Register encoding 31 selects SP or the zero register according to the operand’s instruction-specific role. The shared coordinate for NZCV assigns N,Z,C,V weights 8,4,2,1. Memory is compared bytewise in little-endian order. The HOL action receives PC incremented by 4 after fetch; the Lean action receives the address of the instruction. BranchProjection.lean proves the signed offset and preincrement normalizations for every immediate and PC including wraparound. The original HOL state equations preserve events, including jump direction. Shared-state projection has no matching events field in Lean.

For broad tests the instruction is at 0x400000. Site tests place it at 0x400000 + 4·site. Seed zero uses Xi=i+1 and NZCV=0, seed one uses Xi=2^64−1−i and NZCV=15. Both use SP=0x430000, Q registers zero and 0xa5 bytes except the four bytes of the fetched instruction. At each step the 64-bit probe reads the eight bytes at the original X4+(X0<<3), with addresses wrapping. HOL equations retain all other writes symbolically. A sampled equal window says nothing about arbitrary memory. Sparse HOL updates that cannot be evaluated as a number get a symbolic status. The exact per-seed equations remain available.

Two original Lean configurations separately test an all-RWX mapping and a mapping executable only at the four code bytes and RW/NX elsewhere. Original HOL has total byte memory and no analogous permission map. Fresh raw semantics can write both diagnostic store targets. With its 48-bit physical bound, permissive data alignment accepts address 13 and rejects 2^64−13. Required data alignment rejects both. PrimeCover’s actual output uses a different, valid aligned buffer.

## Limits of the interfaces

There is one genuine within-Lean checked model transport for PrimeCover. The separate original HOL Light and Lean kernels check universal family laws and concrete equations. Reading back equal numeric projections uses a reviewed external join. No foreign proof is imported as an axiom. The mathematical correspondence of the paired equations on their shared bitvector coordinates is distinguished from a proof-producing importer for the whole original HOL transition relation. No global state isomorphism has been established.

Original HOL seeds include no FPCR/FPSR fields. The selected original Lean model exposes FPSR. Configurations, event fields, memory permissions, exception/fault tagging and nondeterministic ties are retained as one-sided observables. The complete inventory describes support levels at distinct resolutions. A decoder AST can still execute to a tagged unsupported-operation exception. No status table equates a successful parse with universal execution.

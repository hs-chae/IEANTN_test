# Scalar FFTW from ELF entry to the first write syscall

Starting at the actual ELF entry address 0x430000 with SP 0x701110 and the
concrete initial memory and registers specified in README.md, the reduced
AArch64 machine reaches the first write syscall in 10,814 instructions. Both
numerical calls execute from the unchanged producer. The first returns the index
16 coefficient and raises FPSR.IXC. The second inherits that flag and the actual
stack/register contents left by the first. At the final SVC #0, the 136-byte
request reads the 17 reference words in order.

| Model state | Step | PC | Checked observation |
| --- | ---: | --- | --- |
| First call returns | 5,411 | 0x430008 | X0=0x404dd91cbfc1a000, restored SP=0x701110, FPSR=16 |
| Second call enters | 5,415 | 0x400044 | X0=SP=0x701070, LR=0x430018, NZCV=6, FPSR=16; [SP+144] holds the first result |
| Second call returns | 10,810 | 0x430018 | 17 words at SP match the reference, FPSR=16 |
| Before first write | 10,814 | 0x430028 | X8=64, X0=1, X1=0x701070, X2=136, FPSR=16; [X1+144] still holds the first result |

Public proof roots are ScalarProcess.processTrace, accessorReturn, inheritedCaller,
outputReturn, writeArguments, syscallWord and processFirstWrite, all under
ScalarProcess. Every block consumes the exact preceding state; candidate
checkpoints and the two small decoded search tables are checked by Lean.
The 454 short execution proofs are composed into 40 modules, four milestone
segments and a single start-to-SVC theorem. processFirstWrite uses a computation
that stops at the first visit. The additional saved coefficient at SP+144 lies
outside the 136-byte write payload.

The new implementation and replay author was Codex final_review, after completing
its earlier independent read-only review of the underlying campaign. This
implementation reuses the previously frozen scalar execution core and the
arithmetic/reference result, with direct byte regeneration across all three load
segments of ELF SHA-256 32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1.
Lean and leanchecker check the proof objects; the audit rejects axioms other
than propext, Classical.choice and Quot.sound. The fixed FPCR=0 arithmetic
profile, loaded image, concrete initial stack/register values and Arm-to-model
fidelity remain assumptions or scope boundaries. Formal Linux loading, general
initial states and syscall execution remain open. The Linux QEMU observation
separately exercises the real write under the emulator's ordinary initial stack.

The worktree fork was c6a5d4a65b8cc006a284f42a1225922146dbb078. On
2026-12-13 UTC inspection and implementation started at 18:14; the first full
projected run finished at 18:16; independent QEMU single stepping and comparison
of all 136 bytes finished at 18:19. The executable hash for that Ubuntu QEMU 6.2
binary is e1c2ca6bd6d3340d48c9d36b92167b8ad561c3d88051fc27129ac5e3a76f9692.

The full source-build proof and restricted-axiom audit first passed at 18:20 UTC.
At 18:21 UTC QEMU's own register dump showed FPCR=0 throughout and FPSR changing
from 0 at entry to 16 at the first return, still 16 at the second entry/return
and syscall. Its entry NZCV=4 and naturally allocated process SP differ from
the concrete proof entry; the emulator comparison checks the later observations.

The clean 12-worker replay completed at 18:22:45 UTC in approximately 138 seconds.
All 46 new modules rebuilt and passed separate leanchecker replay. Re-extracted
ELF data and regenerated checkpoint proof sources matched byte-for-byte.

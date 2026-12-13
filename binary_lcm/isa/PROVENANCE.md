# AArch64 verification boundary

The ISA is Google DeepMind's [code-verification](https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics) at commit `72cffaefbd014bdc9dea1765251eb851cf02914a`. Its distributed toolchain is Lean 4.35.0. The selected untouched source files also compile under the consumer's Lean 4.34.0-rc2. The build checks the Git revision and tracked-source diff, then compiles the trusted ISA and the comparison-flag lemmas from source on that common toolchain.

The relevant upstream files are [Syntax, Decode, Memory, State, Eval and Semantics](https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Trusted/ISA). `CpuProgram.fetchMem` requires a four-byte aligned address with executable permission on all four bytes. It reads a 32-bit little-endian word and applies `decode`. `Step.exec` applies `execInstPure` to each fetched ordinary instruction. The OS and VM metadata extensions used here are both `Unit`. The [ProofLib guide](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/ProofLib/README.md) describes the upstream verification library. We reuse the arithmetic semantics and the proved subtraction/carry/zero lemmas of `ProofLib/BV/Flags.lean`. The latter imports only the trusted evaluator. The accepted modules require no project-specific execution axiom or native evaluation result.

`UpstreamExample.lean` reproduces the first Euclidean GCD vector in the published [hand-written vectors](https://github.com/google-deepmind/code-verification/blob/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics/Arm64/Testing/Generators/HandWrittenVectors.lean). It executes 19 real fetch/decode transitions over the compiled example bytes and reaches offset 24 with x0 = 21 from 1071 and 462. Its kernel axiom list is `propext, Quot.sound`.

For PrimeCover, `BinaryLCM.Memory.initial_fetch` checks every one of the 41 instruction addresses against decoding the actual bytes. `decodes` checks the word table, and `noSvc` excludes supervisor calls at every site. The sole memory instruction is an indexed 64-bit store. The comparisons read unsigned carry and zero. The proof calculates full architectural flags through the trusted evaluator and tracks the two bits actually read. All instruction operands, register writes, branches, arithmetic, memory effects and the return through x30 are interpreted by the same evaluator. The ABI frame preserves SP, GPRs 19–30 and the full vector register file.

The model concerns single-threaded architectural execution of this leaf with byte permissions. Artifact extraction and loading, the match of the formal model to deployed AArch64 hardware, physical memory, and the Lean kernel occupy separate trust boundaries. The historical x86 executable, Linux harness/syscalls and behavior of arbitrary compiler outputs lie outside the routine theorem.

## Recorded verification

On 2026-12-13 UTC the pinned upstream ISA built at the consumer's toolchain in 23 Lake jobs, including generated native libraries for the upstream module system. A subsequent run of `UPSTREAM_DIR=/tmp/lcm-isa-upstream-1212 ./build.sh /tmp/lcm-isa-confirmed` rebuilt the task modules from source in 108.17 s (maximum RSS 1,722,708 KiB). It reused the completed upstream ISA build and compiled its unmodified flag proof plus the GCD example afresh.

| Root | Transitive kernel axioms |
| --- | --- |
| `decodes`, `initial_fetch`, `output_readback` | `propext`, `Quot.sound` |
| `noSvc` | none |
| `initial_writable` | `propext` |
| `model_step`, `trace_sound` | `propext`, `Classical.choice`, `Quot.sound` |

`model_step` requires a represented state, live instruction index, loaded routine and permission for any store at that step. The trace induction discharges each store check using a proven in-range slot and preserves executable code. The fixed producer supplies the checked trace and the in-range events. `StepReaches` gives convergence for every architectural successor, with an actual finite `Steps` path to the same final state.

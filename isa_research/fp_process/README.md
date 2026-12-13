# Scalar FFTW process-entry replay

The executable is the 64-bit little-endian AArch64 ELF in ../fp/inputs/fftw-scalar.elf,
SHA-256 32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1.
The importer checks the ELF header and all three file-backed PT_LOAD segments against
the original Lean producer and constant bytes and the separate wrapper image.
Process entry is 0x430000. It calls the coefficient accessor for index 16, saves that
return value at SP+144, then calls fftw_output(SP). The entry procedure never
resets FPSR between calls.

The concrete initial state has SP 0x701110, zero X registers other than SP, zero
SIMD registers, NZCV and FPSR, and 640 zero 64-bit RAM cells at 0x6fff00. Its code
is immutable and its stack is read/write, aligned, little-endian memory. FPCR=0
is a fixed semantic profile. The reduced machine represents finite-normal binary64
and signed zeros, nearest-even rounding and accrued inexact. The proved execution
starts at architectural entry with these projected values. Loader setup, address
translation, asynchronous effects, arbitrary Linux initial stacks, syscall effects
and physical CPU conformance lie outside its scope.

The producer bodies reuse FreshFP.FFTCore.tickIn and the frozen Scalar decoder.
The two extra accessor forms use the pinned Arm A64 2019-12 b_cond.xml and
ldr_reg_gen.xml. The B.LS condition is !C || Z. LDR X0,[X20,X19,LSL #3] reads
an aligned little-endian 64-bit stack cell at the scaled effective address.
The same numerical core receives actual intermediate register and memory values.
The harness uses the original scalar integer/memory/branch semantics. A separate
source inspection of svc.xml identifies the final instruction. The target stops
before it, with the Linux AArch64 write arguments available.

From this repository, first build the pinned FreshFP.DecodedScalar dependency, or
use the resulting library path from the independent clean FP replay. The local
builder regenerates candidate checkpoints, checks their source bindings, rebuilds
every wrapper theorem and replays the external Lean proof checker on its
modules. Use two empty output directories for successive full replays.

```sh
(cd isa_research/fp && lake build FreshFP.DecodedScalar)
python3 isa_research/fp_process/tools/rebuild.py \
  --fp-oleans isa_research/fp/.lake/build/lib/lean \
  --out /tmp/scalar-process-replay --jobs 8 --verify-sources
```

For the separate Linux user-mode emulator observation, run
`python3 isa_research/fp_process/tools/qemu.py /path/to/qemu-aarch64-static`.
The emulator starts at the real Linux process entry with its own process stack
and checks the four milestone positions and all bytes written to stdout.
A second emulator pass samples the GPRs, SP, FPCR and FPSR at all five boundaries.
It checks the accrued status and syscall arguments using the runtime SP.

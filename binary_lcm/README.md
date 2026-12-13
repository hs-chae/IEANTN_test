# Running the binary PrimeCover proof

The [Arm-source correspondence](asl/RESULT.md) connects this same routine and returned prime buffer to the official December 2019 A64 specification. Its [combined replay](asl/README.md) rebuilds the original verification and the reference-linked LCM theorem.

From the `binary` worktree, run the following command with Python 3.10+,
Elan and either AArch64 Linux or QEMU Linux user-mode emulation available.

```sh
python3 binary_lcm/verify.py
```

The driver picks the repository's Lean 4.34.0-rc2 toolchain. On x86-64, it
looks for `qemu-aarch64` or `qemu-aarch64-static` on PATH. An absolute
`QEMU_AARCH64` environment variable selects a particular emulator. The
image directory documents how to obtain the exact version used in the replay.
[Image build and emulator instructions](image/README.md)

The first run fetches the repository's locked mathlib dependencies and
requests their compiled cache with `lake exe cache get`. Set
`LCM_PACKAGE_DIR` to reuse a verified directory of pinned generic packages.
The script checks all package revisions and tracked-source cleanliness.
It independently fetches the pinned AArch64 semantics and uses the project's
Lean compiler for the semantics, proofs and old mathematical consumer.

The driver compares the rebuilt ELF with the shipped file, checks all 164
loaded routine bytes, exercises an instruction mutation and runs the executable.
It compiles the fixed instruction trace, the machine model and the historical
Lean consumer. It joins the compiled modules and builds the final theorem in a
single Lean environment. The final output includes the theorem signatures,
axiom lists and checked dependency chain. Results for each invocation are under
`binary_lcm/.build/` in `image.log`, `isa.log`, `trace.log`, `math.log`,
`Producer.log`, `FinalAudit.log`, `returned.bin` and `replay.json`.

## Rebuilding just the trace hints

The branch includes the register snapshots and divisor-loop counts needed by
the kernel. To regenerate these untrusted hints with the recorded QEMU 6.2,
run these commands from the repository root. The CPU log is about 456 MiB.

```sh
mkdir -p binary_lcm/.build/hints
qemu-aarch64-static -singlestep -d cpu,nochain -D binary_lcm/.build/cpu.log \
  binary_lcm/image/primecover.elf > binary_lcm/.build/hints-record.bin
python3 binary_lcm/machine/trace_hints.py binary_lcm/.build/cpu.log binary_lcm/.build/hints
diff -r -x '*.olean' -x '*.ilean' binary_lcm/machine/BinaryLCM/Hints binary_lcm/.build/hints/BinaryLCM/Hints
cmp binary_lcm/machine/BinaryLCM/FixedTrace.lean binary_lcm/.build/hints/BinaryLCM/FixedTrace.lean
cmp binary_lcm/image/historical/reference.bin binary_lcm/.build/hints-record.bin
```

The hints make 454 small proofs possible. Their size, origin and agreement
with the reference record confer no logical authority. Each chunk replays its
straight-line instruction sections and must justify every grouped divisor
iteration. The proof ties every store to its architectural address. The finite
mathematical proof then uses the output read from the returned count and memory.

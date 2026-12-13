# Binary PrimeCover result

**The verified AArch64 producer supplies the finite prime cover in the historical quantitative LCM theorem.** For every natural
n ≥ 10,712,529, let Lₙ = lcm(1, …, n).
Assuming Dusart's Proposition 5.4, Lean proves that some positive integer
m < Lₙ satisfies σ(m) > (1 + 1/(10n)) σ(Lₙ).
The onset and divisor-sum coefficient are those of the historical theorem.
The change is the machine-code verification of its finite input.

## How the binary enters the proof

The unchanged C routine searches down from `((den+1)*a-1)/den`, using trial
division. For input `3273,89693,125,512` it returns **454 primes**, from
**3299 to 90281**. The archive records a different executable for x86-64.
This proof concerns the fresh 164-byte AArch64 routine, linked at `0x400000`.
The full static ELF is 13,064 bytes.

1. `BinaryLCM.producer_correct` applies to **every valid caller state** with
   those five argument registers (including the output pointer), the routine's
   bytes and permissions, and the specified return address. Caller scratch
   registers, flags and initial output contents are arbitrary. The proof
   fetches and decodes all 41 machine words, verifies their effects, establishes
   mandatory termination at the caller, preserves the ABI and identifies the
   complete memory update. The finite checked trace includes nonzero divisors,
   word-range guards, and the bounds for each indexed store. The MADD with an
   all-ones addend implements subtraction of one in unsigned word arithmetic.
2. `BinaryLCM.fixed_output_eq` exhibits an actual returned state from a
   concrete valid initial state. The count in x0 determines how many words are
   read from memory. Lean identifies these words in order with the archived
   prime sequence and proves agreement with the original greedy algorithm.
   It checks 3,325 skipped composites in the source characterization.
3. `BinaryLCM.realized_cover` finds a prime **in that same returned buffer**
   for every real x with 3273 ≤ x < 89693, satisfying x < p < x + x/125.
   The proof checks primality, the initial and adjacent strict edges, and that
   the final prime reaches the tail. At an emitted prime the next edge supplies
   the strict lower inequality. `BinaryLCM.finite_from_binary` passes this fact
   to the old six-prime argument.
4. `BinaryLCM.quantitative` has the exact type of the archived
   `E1Tertiary.LcmFinal.quantitative`. It calls the historical
   `E1Tertiary.LcmSurplus.quantitative_of_gap` using the new finite input.
   `BinaryLCM.quantitative_positive` makes the positivity of the witness explicit.

The analytic input at real x ≥ 89693 is
`Dusart2018.v1.proposition_5_4`: there is a prime in
(x, x + x/(log x)³]. It is an explicit argument of the final theorem. The
historical tail lemma proves 125 < (log x)³ there, giving the required
strict upper endpoint. [Dusart, §5.2, Proposition 5.4](https://doi.org/10.1007/s11139-016-9839-4)

## Completion gates

| Gate | Result | Evidence |
|---|---|---|
| Correct target | Pass | Original producer/driver and old 3273² theorem identified in the pinned capsule; source and output compared byte-for-byte. |
| Real binary | Pass | Rebuilt entire ELF; compared all 164 loaded routine bytes and 41 little-endian words; changed SUB immediate rejected. |
| Producer covered | Pass | Symbolic ISA proofs for each instruction and branch, unsigned multiply/divide/remainder, stores, memory frame, ABI and return. |
| Fixed run closed | Pass | A concrete initial state satisfies the contract. All valid calls terminate with count 454 and the exact readable output. |
| Finite mathematics closed | Pass | `finite_from_binary` quantifies over all reals in the original interval and has no premises. |
| LCM connected | Pass | Kernel-checked dependency path through the returned buffer, every store, actual fetch/decode/execute and the old six-prime argument. |
| Trust stated accurately | Pass | Final types and transitive axiom allowlist checked. Dusart remains a named argument. |
| Reproducible | Pass | Clean task checkout, pinned toolchain, actual emulator output, fresh project proofs and final dependency audit. |

### Measured clean replay

All eight gates passed. Total wall time was **276.5 seconds**.
The instruction-trace build took 33.8 s, the ISA build and its examples
152.3 s, and the historical source/math build 265.6 s. These stages
ran concurrently. The integrated producer, quantitative theorem and final audit
took 0.9 s, 4.6 s and 4.8 s respectively.
The AArch64 ELF ran under QEMU on x86-64 in 3.66 ms including process
startup and reproduced the complete 3,640-byte record. A diagnostic run counted
656,214 routine instructions and 91,432 trial-divisor tests. The mutation check
flipped the decrement immediate and detected the mismatched loaded byte.
[Replay timing](evidence/replay.json) · [Final type and dependency audit](evidence/final_audit.txt)

## Boundaries

The selected DeepMind formal AArch64 semantics specifies the instruction
behavior. Its adequacy for a particular physical CPU, the installed Lean kernel,
and the externally checked ELF-to-image loading procedure remain trust
boundaries. The theorem applies at the numerical routine boundary. The
diagnostic Linux harness, syscalls and real hardware are outside it. QEMU and
the historical x86-64 run provide separate validation. Source/compiler
correctness is unnecessary for the proof of these specific bytes.

The transitive axiom list of the machine-to-LCM roots is
`propext`, `Classical.choice`, `Quot.sound`. The actual type and proof-body audit
also checks that the independently closed historical finite provider does not
occur in the new quantitative proof. Arithmetic for the fixed instance is
kernel checked. The fully quantified producer theorem fixes the numerical
input tuple; the nine additional return cases cover boundary behavior, including
zero fuel, invalid denominators, a failed overflow check, exhausted fuel, and a
failed prime search after one successful store.

The implementation lanes were Codex `lcm_image` (artifact, memory, caller),
`lcm_isa` (decoder and ISA simulation), `lcm_math` (historical mathematics,
source characterization and proof-body audit), and the coordinating Codex
(fixed trace, arithmetic guards and clean replay). These are automated proofs,
source reviews and execution checks. No human or hardware validation is claimed.

## Reproduction and roadmap

Run `python3 binary_lcm/verify.py` from the repository root. The exact commands,
cache options and trace-hint reproduction are in [README.md](README.md).
The shipped binary and file hashes are in
[image/MANIFEST.json](image/MANIFEST.json). ISA inputs and the upstream test
are recorded in [isa/PROVENANCE.md](isa/PROVENANCE.md).
The five mathematical contracts reviewed against the old theorem and the
published tail are listed in [evidence/contracts.csv](evidence/contracts.csv).

**LCM completed → FFTW next → FKS2 ν afterward.** This branch's assignment covers LCM.

## Local revisions and commands

The working branch is `binary` in
`/ryu/hyunsik/playground/independence/codex/jason/ieantn_binary`.
The upstream base was `9f108629`. The image is in `c538a187`, the arithmetic
trace in `90613aee`, the recovered mathematics in `39bccbf3`, and the machine
and LCM integration in `7d604659`. Commit `0e1b32a3` assembles their modules
under the common Lean import prefix. The full proof and extra return cases
were replayed from `47df589ed63be9e541d109c964ac87478d50f947`.

The recorded clean run used the following commands. The previous package
directory caches only the generic dependencies pinned in the Lake manifest.
Every task-owned proof was rebuilt. The alternative dependency-bootstrap
command `lake exe cache get` was also run successfully in the branch worktree.

```sh
git worktree add --detach /tmp/ieantn-binary-lcm-final-1212 47df589e
cd /tmp/ieantn-binary-lcm-final-1212
LCM_PACKAGE_DIR=/ryu/hyunsik/playground/independence/codex/jason/ieantn_qrh_open_20261118/.lake/packages \
QEMU_AARCH64=/tmp/ieantn-lcm-binary-image-tools/x/usr/bin/qemu-aarch64-static \
python3 binary_lcm/verify.py
```

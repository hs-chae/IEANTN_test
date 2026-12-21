# Retained variants

Four designs are genuinely different, and each has value the others lack. All remote refs below were checked with
`git ls-remote` on 2026-12-21.

| | V1 integrated network (recommended) | V2 native-assisted PV layer | V3 Goldbach C/CUDA | V4 AArch64 binary PrimeCover |
|---|---|---|---|---|
| Repository | `hs-chae/IEANTN_test` | `hs-chae/IEANTN_test` | `hs-chae/goldbach_pv` | `hs-chae/IEANTN_test` |
| Branch and commit | `ieantn_consolidation` (local name `consolidation/ieantn-pv-20261221`; base `a35c1ee8`) | `qrh-2pv_B` @ `3cdfef173b23`; fix branch `checkpoint/qrh-2pv_B-fix-20261221` @ `4b81f06a6628` (one commit on top) | `research/goldbach-gpu-semantics` @ `931107af151a` | `binary` @ `7a484d3605f4`; ISA study `binary-isa` @ `8c81712e9de1` |
| Remote status | pushed 2026-12-21. The base `a35c1ee8` is also on `exposure_test` | remote head; the fix pushed 2026-12-21 as `checkpoint/qrh-2pv_B-fix-20261221` | pushed 2026-12-21 (fast-forward from `4fc3d3be962e`) | remote heads. Jason's further unpushed commits are preserved in a bundle; see [HANDOFF.md](../../HANDOFF.md) |
| Bundle | `ieantn_pv_consolidation.bundle` (full history), or `ieantn_pv_consolidation_local.bundle` (commits after `a35c1ee8`); see [VERIFICATION.md](VERIFICATION.md#bundles) | `qrh-2pv_B_fix_local.bundle` (the fix commit; needs `qrh-2pv_B`) | `goldbach_gpu_semantics.bundle` | on the remote |
| Scope | all application families, their consumers, computation records | FKS2 / Table 4 numerics with evidence records, QRH global intervals, Ramanujan pilots, design study | one GPU program, from the compiled H100 binary to the IEANTN Goldbach window | one 164-byte routine, from the binary to the `Lcm.v2` prime-gap input |
| Own check on 2026-12-21 | `check`: 2 sections fail (49 inherited receipts; 384 conclusions without `reason`) | `check`: only the 49 inherited receipts fail. Native-assisted check of all 64 endpoints: 52 pass as published, 64 of 64 with the fix | `semantics/status.py` exit 0 (every gate closed) | not run: needs `qemu-aarch64` |

## When to use which

- **V1** for reading or extending the network. It is the only place where FKS2, QRH, LCM, Ramanujan, the RH frontier and
  their consumers live together. Start with [README.md](README.md).
- **V2** when you want a per-conclusion evidence record of native-assisted checks, or the PVCore pattern (shared contracts,
  update workflow, controls).
  - Its solutions and scripts are in V1.
  - Its `pv-evidence/` records (64 plus 3 controls), `pilots/` and `docs/program-verification/` (462 files) are only in V2.
  - From a fresh checkout, use the local fix branch `consolidation/qrh-2pv_B-20261221`. On `3cdfef1` itself, 12 of
    the 64 native-assisted checks are blocked by a build-target bug; see [VERIFICATION.md](VERIFICATION.md).
- **V3** for program verification of a GPU binary. Its Lean statement file
  `IEANTN/Nodes/GoldbachCountNumerics/v1/Conclusions.lean` is byte-identical to V1's.
  - The node in V1 is still `numerical`, because nothing here imports V3.
  - An adapter would be a solution project whose proof is V3's `Cert.window_count_ieantn`, a kernel-checked
    certificate of the statement. It is not wired here, because doing so would change a node's justification.
  - V3's model-relative route (`HostRun.Consumer.count_128_on_window_tied`) proves only what a model run returning 0
    implies. It is not a proof of the statement.
- **V4** for binary-level verification against an ISA specification. Its FFTW process proofs (`binary-isa/isa_research`)
  feed no IEANTN conclusion.

## One worked example per variant

- **V1.** Program `fks2_table4_transport.c` → `FKS2Numerics.v5.challenge_numerical_pi` → `FKS2.v7.absolute_pi_bound`.
  [README.md](README.md) walks through it.
- **V2.** `native_assisted_check.py check FKS2Numerics.v5.numerical_pi`:
  1. builds `+Solution` in `Solutions/FKS2Numerics.v5`;
  2. extracts the endpoint's type, its closure and its 7 native facts;
  3. checks them against `semantics.json` and the generated challenge;
  4. writes `pv-evidence/FKS2Numerics.v5.numerical_pi.native-assisted.local.json`, with `passed` and method
     `lean-verified-program`.

  If the C file changes, the re-run exits 2 (negative test in [VERIFICATION.md](VERIFICATION.md)).
- **V3.**
  1. The pinned cubin is rebuilt with the recorded `nvcc` command and compared byte for byte (`artifact/build_check.py`).
  2. Its instruction bytes appear in Lean as byte lists (`GoldbachNative/Bytes/*.lean`), compared with the extracted
     text sections (`artifact/text/*.bin`) by `decoder/gen_bytes.py --check`.
  3. A Lean model of the host and device run gives `HostRun.Consumer.count_128_on_window_tied`: what a model run
     returning 0 implies.
  4. Separately, `Cert.window_count_ieantn` proves the IEANTN statement `GoldbachCountNumerics.v1.count_128_on_window`
     by a kernel-checked certificate.
- **V4.**
  1. `binary_lcm/image/primecover.elf`: its 164 loaded routine bytes are executed in the A64 model.
     `BinaryLCM.producer_correct` holds for every valid caller state.
  2. The actual returned buffer (`BinaryLCM.fixed_output_eq`) contains the needed primes (`BinaryLCM.realized_cover`).
  3. `BinaryLCM.quantitative` has the exact type of the archived quantitative LCM theorem. The prime-gap statement for
     (x, x + x/(log x)³] is an explicit argument.
  4. `verify.py` also mutates one instruction and expects the change to be detected.

## Quick starts

**V1** (this branch):

```sh
bash scripts/pv_quickstart.sh
```

**V2:**

```sh
git clone https://github.com/hs-chae/IEANTN_test.git && cd IEANTN_test && git checkout qrh-2pv_B
git fetch /path/to/qrh-2pv_B_fix_local.bundle consolidation/qrh-2pv_B-20261221:consolidation/qrh-2pv_B-20261221
git checkout consolidation/qrh-2pv_B-20261221   # 3cdfef1 plus the checker fix
python3 -m venv .venv && .venv/bin/pip install pyyaml ruamel.yaml
.venv/bin/python scripts/ieantn.py check      # about 20 s; expect only "receipt provenance" to fail
lake exe cache get && lake build              # core
(cd Solutions/FKS2Numerics.v5 && lake exe cache get)   # each solution project is its own Lake workspace
.venv/bin/python scripts/native_assisted/native_assisted_check.py check FKS2Numerics.v5.numerical_pi   # about 10 min the first time
```

**V3:**

```sh
git clone <goldbach_gpu_semantics.bundle> goldbach_pv && cd goldbach_pv
git checkout research/goldbach-gpu-semantics && cd applications/goldbach_gpu_binary
python3 semantics/status.py                   # exit 0; reads the committed clean-build record
bash lean/clean_build.sh /fresh/build/dir     # full replay from source, about 6.2 h on one core per module
```

The report is `report_goldbach_gpu_semantics.pdf`; the closeout is `semantics/CLOSEOUT.md`.

**V4:**

```sh
git clone https://github.com/hs-chae/IEANTN_test.git && cd IEANTN_test && git checkout 7a484d3605f4
QEMU_AARCH64=/path/to/qemu-aarch64 python3 binary_lcm/verify.py
```

Not replayed here, because this machine has no `qemu-aarch64`.

## Related work, not retained as variants

- **`exposure_test`.** It is `a35c1ee8` plus 27 exposure-experiment commits: preregistrations, Astra comparisons,
  withheld-solution graph projections. Its scientific packages are those of V1.
- **`research/buthe-source-first-pv-repair-20261129` (`50784875`).** Pushed on 2026-12-21 as `checkpoint/ivy/buthe-source-first-pv-repair-20261129`.
  It is the RH frontier plus `ButheRepair.v1`, and it is not in V1.
- **Jason's local research.** These are local branches in Jason's clone `ieantn_model_transfer`, preserved in a bundle ([HANDOFF.md](../../HANDOFF.md)):
  `research/model-theorem-transfer`, `compositional-semantics`, `isa-semantic-correspondence` and `semantic-*`. They hold
  binary and ISA semantics for FFTW and other programs, with no IEANTN consumer.
- **Other `goldbach_pv` branches.** `main`, `pv_highperf`, `gpu_fft`, `hs-chae/fp` (the FKS2 C donor) and
  `research/source-correspondence-soundness-20261122`. They hold earlier Goldbach and FFT program work. V3 supersedes the
  Goldbach GPU route, and `hs-chae/fp` survives in V1 as `Solutions/FKS2Numerics.v2`.
- **`teorth/IEANTN`.** The upstream: 779 commits past this fork's base `ef21db9b`, with 62 solution directories the fork lacks
  (Buthe, Rosser–Schoenfeld, zeta nodes). It has none of the PV packages.

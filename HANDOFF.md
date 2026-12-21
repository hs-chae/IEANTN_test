# Handoff: IEANTN program-verification consolidation (2026-12-21)

This branch, `ieantn_consolidation` in `hs-chae/IEANTN_test`, is the recommended checkout for the IEANTN
program-verification (PV) work. Start with [docs/pv/README.md](docs/pv/README.md), or the Korean version
[docs/pv/README.ko.md](docs/pv/README.ko.md). This file records what exists, where it lives and what is left.

Local paths, bundle locations and checksums are in a private supplement, `HANDOFF_PRIVATE.md`. It is kept on the build
machine next to the consolidation workspace and is not pushed.

## 1. Remote refs

Every ref below was checked with `git ls-remote` after the push of 2026-12-21.

| Repository | Branch | Full commit | Content |
|---|---|---|---|
| `hs-chae/IEANTN_test` (public) | `ieantn_consolidation` | the tip of this branch; its parent `df45684ce2be60861e1db78fd68c19bfff76296c` is the last commit verified below | **V1**, integrated network. It is `a35c1ee8` plus docs, scripts and this file |
| `hs-chae/IEANTN_test` | `exposure_test` | `b5816f4e17fabb7e29909ec3f55ef0d753a27557` | holds the V1 base `a35c1ee8cc6c648379b3c0cbe5c854f438dc5795`, plus exposure-experiment records |
| `hs-chae/IEANTN_test` | `qrh-2pv_B` | `3cdfef173b23ffd0d282ef8299055ff507c952a9` | **V2** as published: native-assisted evidence records, PVCore, pilots, design study |
| `hs-chae/IEANTN_test` | `checkpoint/qrh-2pv_B-fix-20261221` | `4b81f06a66289a8947c77ceedfb2adf6caffc146` | V2 plus one fix to `scripts/native_assisted/native_assisted_check.py`. Use this for V2 |
| `hs-chae/IEANTN_test` | `checkpoint/ivy/buthe-source-first-pv-repair-20261129` | `50784875fdcd8b0a395973e2fb8d73ff6e303ae6` | Ivy's Büthe repair (`ButheRepair.v1`) on top of the RH frontier. It is not merged into V1 |
| `hs-chae/IEANTN_test` | `binary`, `binary-isa` | `7a484d3605f45dde5c4aae98afb9a7a32e8f0a9f`, `8c81712e9de1f765e9276587c7fdfa832ddd04f0` | **V4**, the AArch64 binary PrimeCover, as published by Jason |
| `hs-chae/goldbach_pv` (private) | `research/goldbach-gpu-semantics` | `931107af151aa77186101660eb9cbfcce697f953` | **V3**, Goldbach C/CUDA from the H100 binary to the IEANTN window statement. Fast-forwarded from `4fc3d3be962ec5d839805dae4967fbe57787efc8` |
| `teorth/IEANTN` | `main` | `c5279c561371cb0aa5775c2025407b7fd5c7252c` | upstream: 779 commits after this fork's base `ef21db9b`. It is not merged |

## 2. Integrated and separate components

**Integrated in V1.** By commit ancestry, all eleven `research/*` branches of `IEANTN_test`:
- the LCM → d01/d02 → Ramanujan → RH chain up to `research/rh-frontier-prime-gaps-pnt-pv-20261128`;
- `research/qrh-pv-synergy-20261114` (computation records, build records, `MomentPNT.v1`);
- the solutions and scripts ported from `qrh-2pv_B`;
- the FKS2 C donor overlay from `goldbach_pv` `hs-chae/fp`.

[docs/pv/COVERAGE.md](docs/pv/COVERAGE.md) has the matrix, and [docs/pv/PROVENANCE.md](docs/pv/PROVENANCE.md) has the
paths.

**Separate:**
- **V2.** `pv-evidence/` (64 attestations and controls), `pilots/` and `docs/program-verification/` live only on
  `qrh-2pv_B` and its fix branch.
- **V3.** `goldbach_pv`. Its `GoldbachCountNumerics/v1/Conclusions.lean` is byte-identical to V1's, but nothing imports
  V3, so the V1 node stays `numerical`.
- **V4.** `binary` and `binary-isa`. The FFTW proofs there feed no IEANTN conclusion.
- **Büthe repair.** It is on its checkpoint branch only.
- **Jason's later ISA, semantics and model-transfer research, and his GPU-FFT work in `goldbach_pv`.** These are
  preserved in bundles only (section 7).

## 3. Work done in this task

**On the V1 branch.** The branch adds:
- `docs/pv/`: guide in English and Korean, coverage matrix, variants, provenance and verification record;
- `scripts/pv_quickstart.sh` and `scripts/pv_reason_evidence.py`;
- `docs/pv/REASON_EVIDENCE.json`;
- a root README pointer, and this file.

It changes no Lean statement or proof.

**Outside V1:**
- **V2.** One fix commit (`4b81f06`). The checker now builds `+<root_module>`, the module the extractor imports.
- **Replays.** These are recorded in [docs/pv/VERIFICATION.md](docs/pv/VERIFICATION.md):
  - fresh-clone and bundle-restore quick starts;
  - all 12 V1 build records re-derived and equal to the committed ones;
  - all 64 V2 attestations re-derived on the fix branch and equal to the committed ones;
  - V3 checks from a bundle;
  - one negative test per design.

**Since the report of 10:02 UTC.** Only preservation was done:
- the pushes in section 1;
- the bundles in section 7;
- removal of local paths from the docs;
- this file.

No new verification was run.

## 4. Outstanding failures and their causes

- **V1 `python3 scripts/ieantn.py check` exits 1, in two inherited sections.**
  - *Receipt provenance (49).* Receipts copied from `teorth/IEANTN` name that repository.
  - *Computations and build records (384 conclusions in 102 node versions).* These `lean-noncompliant` conclusions have
    no `reason` field, because they predate it.
    - A `reason` must come from a build record, so none was set.
    - [docs/pv/REASON_EVIDENCE.json](docs/pv/REASON_EVIDENCE.json) lists them. For 219, the authors' `#print axioms`
      output shows standard axioms only. 165 have no record, and 37 are not Lake projects.
- **V2 on `qrh-2pv_B` as published.** 12 of the 64 native-assisted checks are blocked from a fresh checkout.
  - `lake build Table4Evolution` builds a library, not the module the extractor imports.
  - The fix branch passes 64 of 64.
- **Not replayed: the sealed-source packages.** `LCMSourcePV.v1`, `RamanujanSourcePV.v1`, `RHContinuation.v1`,
  `RHFrontier.v1` and `MomentPNT.v1` (full route) need hours, namespaces or a pinned Clang.
  - Their first steps were run for LCM (unpack and hash check) and MomentPNT (input check).
  - The next commands are in VERIFICATION.md, "Not replayed here".
- **V4 is not replayed.** It needs `qemu-aarch64` or AArch64 Linux.
- **Known weaknesses.**
  - A plain `lake build` does not notice a changed `include_str` source. Use `check` and `build-record`.
  - V2's `check` does not compare attestation hashes with the tree.
  - V3's `status.py` does not read the cubin; `artifact/build_check.py` does.
  - Consumers such as `FKS2.v7` are `none-yet`, so a failing provider is reported only at the provider.

## 5. Reproduction

Requirements:
- Linux x86-64, Git, elan with Lean `v4.34.0-rc2`;
- Python 3.10+ with `pyyaml`;
- network for the Mathlib cache;
- about 21 GB of disk for the checkout, plus 8 GB for `~/.cache/mathlib`.

No GPU is needed.

```sh
git clone -b ieantn_consolidation https://github.com/hs-chae/IEANTN_test.git IEANTN_pv && cd IEANTN_pv
bash scripts/pv_quickstart.sh                    # about 13 min; prints QUICKSTART OK
PV_SKIP_BUILD=1 bash scripts/pv_quickstart.sh    # metadata only, about 20 s
python3 scripts/ieantn.py build-record FKS2Numerics.v5 --conclusion numerical_pi   # one build record
```

Each `Solutions/*` directory is its own Lake workspace. Run `lake exe cache get` in it before its first build, or
Mathlib compiles from source.

**V2:**
```sh
git checkout checkpoint/qrh-2pv_B-fix-20261221
python3 scripts/native_assisted/native_assisted_check.py check <conclusion>
```
`check-all` runs every endpoint. Each solution project needs its own `lake exe cache get` first.

**V3.** Clone `hs-chae/goldbach_pv`, branch `research/goldbach-gpu-semantics`, and go to
`applications/goldbach_gpu_binary`:
- `python3 semantics/status.py`;
- `python3 artifact/build_check.py`, which needs the recorded `nvcc`;
- `python3 decoder/gen_bytes.py --check`;
- full replay: `bash lean/clean_build.sh <fresh dir>`, about 6.2 h.

**V4.** `QEMU_AARCH64=/path/to/qemu-aarch64 python3 binary_lcm/verify.py` on `binary`.

## 6. Running jobs and resumable work

- No job of this task is running. Every background build and replay finished before the push.
- **Resumable:** the 384 missing `reason` fields, one `build-record` per node version, in any order. The list is in
  [docs/pv/REASON_EVIDENCE.json](docs/pv/REASON_EVIDENCE.json).

## 7. Material kept only on the build machine

These were not pushed. Each is a verified Git bundle, and paths and sha256 are in `HANDOFF_PRIVATE.md`. A thin bundle
needs the GitHub branches of its repository as prerequisites.

| Bundle | Content | Why not pushed |
|---|---|---|
| `jason_ieantn_isa_semantics.bundle` | Jason's 42 local `IEANTN_test` refs with commits not on GitHub: `binary-isa` (932 commits ahead), `research/model-theorem-transfer`, `research/compositional-semantics`, `research/isa-semantic-correspondence`, `semantic-*`, `compiler-transforms` and others | 7 files of 109–156 MB exceed GitHub's 100 MB limit; another researcher's in-progress work |
| `jason_goldbach_pv.bundle` | Jason's local `goldbach_pv` branches: `gpu_fft*` (up to 864 commits ahead) and `fks2_sum_*` | 2 build logs of 103 and 136 MB exceed the limit |
| `jason_goldbach_pv_uncommitted.patch` | uncommitted edits to 2 report files in Jason's `goldbach_pv` working tree | his working tree was not modified |
| `small_pv_experiments.bundle` | Agent B `pv8-A`, `pv8-B`, `pv8-U`, `pv-node-split-exp`; Ivy `poc/full-network-winners-a`, `ivy/verified-numerics-integration-20261006`, `research/qrh-computation-next` and others | unreviewed experiments, some from exposure studies; not published |
| `ivy_buthe_roundoff_audit.bundle` | a one-commit repository, `research/buthe-source-roundoff-audit-20261201` | separate history, not an `IEANTN_test` branch |

The bundles of V1, V2 and V3 from the task are also kept. They are now redundant with the remote branches.

## 8. Recommended next steps

1. **Close the missing `reason` fields** with `build-record`. Start with the 219 conclusions whose recorded axioms are
   standard, and commit the build records.
2. **Fold the V2 checker fix** into `qrh-2pv_B`, or port `pv-evidence/` and the native-assisted checker into V1, so that
   one checkout carries both kinds of record.
3. **Wire V3 into V1, after review.** Add a solution for `GoldbachCountNumerics.v1.count_128_on_window` whose proof is
   V3's kernel-checked `Cert.window_count_ieantn`. This changes the node's justification.
4. **Run the sealed-source replays** on a machine with user namespaces and the pinned Clang. Run V4 where `qemu-aarch64`
   exists.
5. **Merge Büthe and upstream.** Decide whether `ButheRepair.v1` joins V1, and plan a merge with `teorth/IEANTN` (779
   commits).
6. **Publish Jason's ISA work** after moving the oversized JSONL and log files to Git LFS or external storage, and only
   with his review.

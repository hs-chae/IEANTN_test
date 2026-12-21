# Verification record (2026-12-21)

**Machine.** Linux x86-64, 128 cores; builds pinned to cores 64–127 with `nice -n 15`.

**Toolchain.** Lean `v4.34.0-rc2` (elan) and Mathlib `71a80585ee`.

**Caches.** `lake exe cache get` reused files already in `~/.cache/mathlib`. It reported "No files to download" and
decompressed 8,675 files. No other cache and no build directory was reused. Each fresh checkout below was cloned from
Git, not copied from a worktree.

The evidence tiers are kept apart:
- *Rebuilt here*: compiled on this date from a fresh checkout.
- *Earlier receipts report*: committed records from other runs, not rerun here.
- *Not done*: what was not attempted or could not run.

A passing build alone proves none of the stronger claims. The build records, `check` and the negative tests below are
what bind a result to its source.

## V1: this branch (integrated network)

| Step | Command | Result | Time |
|---|---|---|---|
| fresh clone at `a35c1ee8` (68,142 files) | `git clone` + `git checkout --detach a35c1ee8` | ok | not measured |
| Mathlib cache, root | `lake exe cache get` | exit 0 | 103 s |
| core build | `lake build` | exit 0, 9,411 jobs | 55 s |
| Mathlib cache, example workspace | `cd Solutions/FKS2Numerics.v5 && lake exe cache get` | exit 0 | 46 s |
| worked example | `lake build Solution FKS2Table4.Replay FKS2Table4.Comparison` | exit 0, 9,036 jobs | 477 s |
| build record re-derived | `python3 scripts/ieantn.py build-record FKS2Numerics.v5 --conclusion numerical_pi` | `passed`. It states the challenge, has 7 `native_decide` steps and hashes 181 files. Status, statement, axioms, theorem and file hashes equal the committed record | 67 s |
| repository check | `python3 scripts/ieantn.py check` | exit 1: `receipt provenance` (49) and `computations and build records` (384), as documented | 20 s |
| quick start, metadata only | `PV_SKIP_BUILD=1 bash scripts/pv_quickstart.sh` | `QUICKSTART OK` (only the two documented sections fail) | 20 s |

The solution workspaces are separate Lake projects. Without their own `lake exe cache get`, `lake build` in a solution
directory starts compiling Mathlib from source. The first attempt here did exactly that and was stopped. The quick
start runs the cache step in both workspaces.

### Negative test (V1)

Run in the disposable fresh clone (`verify/v1_negative.log`). One digit of a decimal literal in
`Solutions/FKS2Numerics.v5/c/fks2_table4_transport.c` was changed (`…23046875` → `…23046871`).

| Mechanism | Before | After the change | After restoring |
|---|---|---|---|
| `check`, computations section | FKS2Numerics.v5 clean | **flags it twice**: the C file no longer matches its recorded sha256, and the build record is stale (1 file changed) | clean |
| plain `lake build Solution` | ok | **exit 0 in 5 s.** Lake replays the old objects, because a change to an `include_str` file does not trigger recompilation | ok |
| `build-record` (forces recompilation of the 23 files that embed sources) | passed | **failed** (`lake build` exited 1) | passed (70 s) |

So the source identity is enforced by `check` (sha256 of the program) and by `build-record`, not by a plain Lake
build. A reader who changes a program and only runs `lake build` will see a stale success.

**Downstream chain.** `FKS2.v7.absolute_pi_bound` consumes `FKS2Numerics.v5.numerical_pi`. With the provider's
program changed, `check` reports the provider. `check_computations` inspects only conclusions that carry a
computation record or a build record, so by construction it reports nothing for the consumer, whose own
justification is `none-yet`. A reader must follow the import to the failing provider. No consumer build was run
with the changed program.

### Earlier receipts report (not rerun here)

- **LCM, Ramanujan and RH packages.** Each package README and its `*_RESULT`/`ledger` files record a source replay:
  - the LCM source-first replay rebuilt 1,792 modules and audited 16 final declarations with standard axioms;
  - PrimeCover rebuilt 158 modules and ran six C cases.

  These figures come from `EXPOSURE_BASELINE_STATUS.md` on `exposure_test`, Ivy's run of 2026-12-15. They need sealed
  sources, Linux namespaces and a pinned Clang. The exact commands are in `Solutions/LCMSourcePV.v1/README.md`
  ("Reproduce from source"), `Solutions/RamanujanSourcePV.v1/` and `Solutions/RHContinuation.v1/integration/reproduce_public.py`.
- **MomentPNT.v1.** Its authors report standard axioms on a 4,486-module parent. Its `reason` is `workflow-cannot-run`,
  taken from that note.
- **The 219 conclusions in [REASON_EVIDENCE.json](REASON_EVIDENCE.json)** whose committed `#print axioms` output shows
  standard axioms only.

## V2: `qrh-2pv_B` @ `3cdfef1`

| Step | Result | Time |
|---|---|---|
| `python3 scripts/ieantn.py check` | exit 1, only `receipt provenance` (49). `program-verification evidence (local, non-official)`: ok | 20 s |
| `lake exe cache get`; `lake build` (core) | exit 0; exit 0 | 81 s; 24 s |
| `Solutions/FKS2Numerics.v5`: cache; build | exit 0; exit 0, 9,037 jobs | 88 s; 478 s |
| `scripts/native_assisted/native_assisted_check.py check FKS2Numerics.v5.numerical_pi` | exit 0: `passed method=lean-verified-program native=7` | 42 s |

### Negative test (V2)

Run in the disposable worktree (`verify/v2_negative.log`). The same digit was changed in the same C file.

| Mechanism | After the change | After restoring |
|---|---|---|
| `check`, section `program-verification evidence (local, non-official)` | **still ok.** The section checks that each record exists and passed. It does not compare the record's hashes with the tree. | ok |
| `native_assisted_check.py check FKS2Numerics.v5.numerical_pi` (rebuilds and re-extracts) | **exit 2 (fails)** | exit 0 (65 s) |

So in V2 a changed program is caught only when the native-assisted check is re-run. A stale record still reads as valid to `check`, and so does every consumer that relies on it. V1's `computation` records close this gap for the conclusions that carry them, because `check` compares their sha256.

## V3: `hs-chae/goldbach_pv` @ `931107a`

| Step | Result |
|---|---|
| bundle `goldbach_gpu_semantics.bundle` (36.7 MB) restored with `git clone -b research/goldbach-gpu-semantics` | ok |
| `python3 semantics/status.py` in the restored clone | exit 0; every gate closed (AUDIT, BASE, H, HW, M, P, T, W) |
| `python3 artifact/build_check.py` (rebuild with the historical `nvcc` command and compare bytes; no GPU) | `ok: true` |
| `python3 decoder/gen_bytes.py --check` | exit 0 |

**Negative test** (`verify/v3_negative.log`):
- **One byte of the Lean byte list changed** (`GoldbachNative/Bytes/Initialize.lean`).
  - `status.py` exits 1, because `lean/` changed since the build record.
  - `gen_bytes.py --check` exits 1.
  - Restored: both are back to 0.
- **One byte of the pinned cubin flipped** (file offset 7360, inside `gd_initialize`).
  - `build_check.py` exits 1.
  - `extract_text.py` refuses the file.
  - `status.py` and `gen_bytes.py --check` stay 0, because they read `lean/` and the extracted sections, not the cubin.
  - Restored: all are back to 0.
  - The binary's identity is therefore checked by step 1 of that project's README (`build_check.py`), not by `status.py`.

**Earlier receipts report.**
- Clean builds `evidence/proof_build/20261220T075229Z` (7388015) and `20261220T124540Z` (17823dc): 22,176 s from source,
  1,921 endpoints, standard axioms only.
- Twelve independent review passes. Its full replay is `bash lean/clean_build.sh <fresh dir>`, about 6.2 hours.

## V4: `binary` @ `7a484d3`

**Not done.** Its replay `python3 binary_lcm/verify.py` needs `qemu-aarch64` or AArch64 Linux, and this machine has
neither. Next command, on a machine with the emulator:
`QEMU_AARCH64=/path/to/qemu-aarch64 python3 binary_lcm/verify.py`.

## Bundles

The new commits of this branch are local only, so the branch is exported as Git bundles. Each bundle was restored with
`git clone` into a new directory, without the original worktree (`verify/fresh_bundle.log`).

**Tested bundle `ieantn_pv_consolidation_ef0a78b.bundle`.** It holds the branch at `ef0a78ba02a0`, the commit before
this section was written.

| Step | Result | Time |
|---|---|---|
| `git bundle create <bundle> consolidation/ieantn-pv-20261221` | 711,593,972 bytes, sha256 `df7ec785b8a29335f13d3d33c910f67fa1a3f29d9b5c458ebe6b38c930607fff` | 3 s |
| `git clone -b consolidation/ieantn-pv-20261221 <bundle> <new dir>` | HEAD `ef0a78ba02a02ab262be8ab68802f49e3ab452af`, 68,151 files | 17 s |
| `bash scripts/pv_quickstart.sh` in the restored clone | exit 0, `QUICKSTART OK`. Root cache 69 s; core build 52 s; example cache 82 s; example build 488 s; build record re-derived and equal to the committed one, 68 s; `check` 20 s, only the two documented sections fail | 779 s |
| `git status` afterwards | 0 tracked changes | |
| disk use after the quick start | 21 GB in the checkout, plus 7.9 GB in `~/.cache/mathlib` | |

**Final bundles.** They are built from the commit that adds this section, so that commit cannot record their checksums.
Sizes and sha256 are in `SHA256SUMS` next to the bundles. `git diff --stat ef0a78b..<final>` touches `docs/pv/` only.
- `ieantn_pv_consolidation.bundle`: the whole branch history (727 commits: 603 upstream commits up to the fork base, 124
  after it). It is self-contained.
- `ieantn_pv_consolidation_local.bundle`: only the commits after `a35c1ee8`. It needs `a35c1ee8`, which is on the
  remote branch `exposure_test`:

  ```sh
  git clone --single-branch -b exposure_test https://github.com/hs-chae/IEANTN_test.git IEANTN_pv && cd IEANTN_pv
  git fetch /path/to/ieantn_pv_consolidation_local.bundle \
      consolidation/ieantn-pv-20261221:consolidation/ieantn-pv-20261221
  git checkout consolidation/ieantn-pv-20261221
  ```

**What the full bundle carries.** The tree of `a35c1ee8` and its published history are included unchanged.
- **Credentials.** None were found. Eleven patterns (API keys, access tokens, private-key blocks, bot tokens) were
  searched in all 41,016 blobs reachable from the branch, and there were 0 hits.
- **Build caches.** There are no Lake build directories, `.olean` files or Python caches.
- **Run records committed by earlier experiments:**
  - 20,261 `.stderr`, `.stdout`, `.time`, `.resources`, `.log` and `.trace` files;
  - 97 `.jsonl` files, which are resource samples, schedules and some agent command events.
- **Host paths.** 18,995 files record absolute paths of the build machine (`/ryu/hyunsik/…`). Examples are the `PATH`
  in sandbox launch records and strace lines.
- **Binaries:**
  - 3 compiled evidence objects, `Solutions/RHContinuation.v1/parabolic/evidence/clog-final-current-v2/native_log_workload-*/verified_finite_log.so`;
  - 22 vendored Python wheels, in `docs/d01-d02-repair-rerun-20261118/frontiers/plot-wheels/`.

None of this was filtered. Removing it would rewrite the published history, which this task keeps intact. The
local-commits bundle carries none of it.

**Separately required.**
- Git, and elan with Lean `v4.34.0-rc2` (from `lean-toolchain`).
- Python 3 with `pyyaml`. `check` and `build-record` need nothing else. The node-editing commands of
  `scripts/ieantn.py` also need `ruamel.yaml`.
- The Mathlib cache, `lake exe cache get`: about 8,700 files, fetched once per Lake workspace (the root, and
  `Solutions/FKS2Numerics.v5` for the example).
- No GPU.

**V3 bundle `goldbach_gpu_semantics.bundle`.** It is 36,761,603 bytes and holds `research/goldbach-gpu-semantics` @
`931107a`. Its sha256 is in `SHA256SUMS`, and its restore and checks are in the V3 section above.

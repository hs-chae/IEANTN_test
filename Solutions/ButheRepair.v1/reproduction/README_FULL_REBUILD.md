# Complete source-cold application reproduction

`reproduce_all_v2.py` rebuilds every application module in the selected canonical
source map. Only pinned generic Lean/Mathlib dependency objects are inherited.
Old application objects, including earlier objects from this study, are excluded.
The initial503-module map includes every105 packed numerical module,126 actual C
source trace modules,42 Fan numerical source modules, and the complete finite,
global-theta, actual Axler, Lee, LP, all-range Fan and real-Phi iteration consumers.
Its precise roots and every source/compile-time asset hash are in
`APPLICATION_SOURCE_MAP_v3.json`. The final
`APPLICATION_SOURCE_MAP_FINAL_v1.json` includes522 compiler identities:521
application/proof modules and one isolated statement-type fixture. It includes18
canonical Solution wrappers, exact-type/source-dependency audits, the stronger
psi-only Fan composition, its exact iteration coefficient and the preserved
integer-input bridge.

## Generic environment from a clean machine

Use Linux with Python3.10 or newer, Git, GNUtime, GCC and the pinned Lean toolchain
`leanprover/lean4:v4.34.0-rc2` (commit6a10ac8c22beadecabdbb0919c2b50214762f91d).
Fetch mathlib4 at commit71a80585ee495fc24472fd0eaffc89d94e4fd8d6 and its manifest
packages, then build or fetch its generic cache with that pinned toolchain. The
exact eight dependency commits are recorded by `make_generic_context.py`; it
checks all revisions and constructs a context containing only generic libraries:

    python3 make_generic_context.py --lean /absolute/path/to/lean \
      --mathlib /absolute/path/to/mathlib --out /absolute/path/to/generic-context.json

The context contains machine-specific local paths, so generate it locally; no
private account context or old application object bank is required.

## Run the full build

From the `reproduction` directory, use a fresh output directory outside the repo:

    python3 reproduce_all_v2.py --repository /absolute/path/to/IEANTN \
      --context /absolute/path/to/generic-context.json \
      --manifest APPLICATION_SOURCE_MAP_FINAL_v1.json \
      --out /absolute/path/to/fresh-workspace --jobs 4

After successful completion, synchronize the worker progress snapshot with the
accepted result without changing the executed master's source:

    python3 finalize_build_status.py --workspace /absolute/path/to/fresh-workspace

The actual study uses the existing resource guard with CPUs32–35 and64GiB
aggregate memory for four Lean-j1 processes. The output directory is the guard's
actual workspace, so its disk measurements include all generated artifacts.
Choose resource allowances from genuinely available RAM and independent disk
capacity; no4GiB per-process ceiling is imposed.

Before compiling, the runner regenerates the exact grid, all105 packed proof
sources, all126 C trace proof sources, old/signed postchecks, three source
frontends, all real-block consumer sources and42 Fan numerical sources. Every
regenerated Lean file must match the canonical source hash. It exhaustively
replays all13,398 actual C moment outputs in four compiler builds, and executes
the finite theta C program in those four builds, checking stdout rather than just
process status. The endpoint-log reproducer uses a separate entirely fresh
application proof closure and never supplies objects to the main build.

Every main application source is snapshotted under its compiler module identity.
The two original Ramanujan C files read by `include_str` are snapshotted at the
exact relative paths, with independent source hashes. Missing these assets was
caught by the first cold attempt; the failed attempt is preserved separately.
The corrected map changes packaging, not mathematical statements or source code.

A dependency scheduler compiles four ready modules at a time. Each module must
finish successfully, have no proof-admit/error diagnostic and only standard
printed proof axioms. Receipts contain exact commands, source/object/log hashes,
walltime and measured peak RSS. Whole-group memory/OOM and actual disk measurements
are recorded separately. The final dependency audit remains mandatory before
claiming the entire network closure.

## Append final roots without repeating the numerical bank

The original `reproduce_all.py` is retained byte-for-byte as the executed producer
for the accepted503-module initial run. Use `reproduce_all_v2.py` for current clean
builds and all appends. The updated version validates both numerical/log stage
receipts, reruns unfinished stages, preserves incomplete attempts, retains OOM
counters even when `memory.peak` is unavailable, and explicitly enables kernel
checks on newly compiled modules. The large numerical bank is not repeated.


To complete an existing accepted503-module initial run, append the final map with
this exact command and the SAME output directory:

    python3 reproduce_all_v2.py --repository /absolute/path/to/IEANTN \
      --context /absolute/path/to/generic-context.json \
      --manifest APPLICATION_SOURCE_MAP_FINAL_v1.json \
      --out /absolute/path/to/existing-503-workspace --jobs 4 --resume
    python3 finalize_build_status.py --workspace /absolute/path/to/existing-503-workspace

Every existing source,
object and compiler-log association is revalidated; only this clean run's own
fresh objects are reused. Old result receipts are preserved in `history/`.
Changing an already ACCEPTED snapshotted source is rejected. An incomplete,
unaccepted snapshot may be preserved under `history/` and replaced before retry.
The standalone source-map producer `prepare_application_map_v2.py` accepts explicit new canonical sources,
which remain unaccepted until this fresh Lean compilation succeeds.

The complete application build is run once, rather than tripling the expensive
packed bank under Python optimization modes. Actual CLI/input validation is tested
normally, with-O and with-OO; malformed JSON, duplicate keys and invalid concurrency
fail before any acceptance receipt. No acceptance uses Pythonassert.

`RESULT.json` is written only after every mapped source and reproduction stage
passes. `PROGRESS.json` is a live status, never proof acceptance. The initial
selected roots are not silently described as the later full Solution closure.
Generated data are small streamed records; no large prime lists are retained.
Preserve accepted source/proof receipts and essential outputs. Remove only
verified-regenerable experiment-owned temporary artifacts after final procedures
have been checked, never original sources or unrelated workspaces.

## Generated statement types and the actual proof environment

The final audit compares the actual Solution types with the repository's generated
Challenge specifications in a separate Lean environment. Challenges deliberately
contain permanent statement placeholders. They are explicitly labeled
`statement-type-fixture` in the final map and are never counted as proved claims.

The runtime fixture is source-compiled into `audit-type-objects`. Ordinary proof
workers use only `objects` plus pinned generic libraries. For the comparison, a
complete `audit-view` hardlinks the validated SAME-RUN fresh proof namespace and
adds the newly compiled fixture. Only the fixture compiler and CanonicalAudit use
that view; a partial extra IEANTN search root is avoided. The map forbids ordinary
proof import edges to type fixtures. CanonicalAudit checks its actual environment
contains no Challenge module, then reads the fixture's types separately, and checks
the actual proofs' standard axioms and complete source/numerical dependencies.

The scoped proof-source audit distinguishes these isolated specification
placeholders from actual mathematical proof admissions. The pinned Lean compiler
has also rejected deliberately ill-typed addDecl values under both its normal
kernel-checking default and explicit `debug.skipKernelTC=false`; those controls
are outside the mathematical source map.

## Focused evidence-bundle portability check

`RUNTIME_SOURCE_INVENTORY_v1.json` records every selected Lean source, compile-time
C asset, active Python child route, external parser/interpreter template,
numerical producer, frozen generator template and optional resource-guard helper.
Generate generic-context.json locally; private paths and old application objects
are not bundle inputs. From an extracted focused repository, run:

    python3 Solutions/ButheRepair.v1/reproduction/reproduce_small_routes.py \
      --repository /absolute/path/to/extracted-IEANTN \
      --context /absolute/path/to/local-generic-context.json \
      --workspace /absolute/path/to/fresh-small-workspace

This regenerates every numerical/frontend proposal, replays all physical finite
and moment outputs, and rebuilds the separate fresh LOG proof closure. It checks
archive portability without repeating the large numerical application bank, and
its receipt explicitly does not claim a new full-application build.

`lakefile.toml` registers the exact selected sources in13 source-directory groups,
with Solution as its default target and adversarial moment-source checks as a
separate optional library. The recorded accepted build is the modular source-cold
runner; Lake registration alone is not reported as an executed Lake build.

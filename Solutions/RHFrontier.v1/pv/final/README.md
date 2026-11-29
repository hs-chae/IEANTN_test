# Reproduce the frozen final mathematical consumers

This package pins all 250 registered mathematical library roots of the campaign's
frozen Lake configuration and their 2,393 application-source dependencies.
The explicitly optional native-assisted regression library is excluded. This is
an import/proof replay scope, **not** a completed primary-source claim census.

`SOURCES.json` pins 1,297 repository source files, 1,096 deterministically
regenerated population Lean files, and 1,005 CSV sidecars. Logical module names
have one explicitly resolved source identity. The inherited scalar
`PopulationSourceFinal` and the new `PopulationFrontierSourceFinal` remain
distinct. B25's `Consumer` and `FullRH` use their original source producers;
unrelated files with the same short names are not substituted. Vendored
LeanCert modules are compiled as application sources, not treated as generic
trusted dependencies.

## Clean inputs

Use the complete research checkout, Linux x86-64, Python 3, GCC, GNU `time`,
Git, and the exact Lean 4.34.0-rc2 binary. Build a generic-only context with the
public bootstrap; do not use a predecessor application cache or an unpinned
`elan which` result.

```sh
REPO=/absolute/path/to/research-checkout
WORK=/absolute/path/to/fresh-owned-output
LEAN=/absolute/path/to/lean-4.34.0-rc2-linux/bin/lean
mkdir -p "$WORK"
python3 -B "$REPO/Solutions/RH080Next.v1/reproduction/bootstrap_context.py" \
  --fetch --workspace "$WORK/generic" --compiler "$LEAN" \
  --output "$WORK/generic-context.json"
python3 -B "$REPO/Solutions/RHFrontier.v1/pv/d30/prepare_lake.py"
```

The compiler SHA-256 is
`e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.
The bootstrap checks all eight generic dependency commits. D30 preparation
extracts original source inputs and deterministically emits its 11 registered
main proof modules; it does not supply proof objects.

Reproduce the numerical programs, source frontends, fixed execution proofs and
population source/CSV groups using
[the numerical reproduction instructions](../REPRODUCING_SOURCE_FIRST.md).
For the full population replay, the resulting source directory is
`$WORK/numerical/population-updated/sources` when the numerical entry point used
`--out "$WORK/numerical" --experiment all --mode proof`. Preserve its actual C
build/run receipts and the separate D30 receipts described in
[the D30 package](../d30/README.md). These commands regenerate data from sources;
no stored prime list, numerical answer, `.olean` file or task-machine directory
is a clean input.

## Final source replay

Run the following only after resource admission, inside an experiment-owned
300 GiB/noSwap cgroup. Before admitting that cgroup, genuinely available RAM
must be at least 1 TiB; check free disk separately, preserve host resources and
supervise total owned scratch and execution time. The 300 GiB bound is needed
for the inherited finite-psi source-execution leaf, whose earlier exact kernel
check used about 191 GiB compiler RSS. The script weights simultaneous jobs;
it does not implement host admission or replace the external supervisor.

```sh
python3 -B "$REPO/Solutions/RHFrontier.v1/pv/final/reproduce.py" \
  --repository "$REPO" --context "$WORK/generic-context.json" \
  --population-sources "$WORK/numerical/population-updated/sources" \
  --out "$WORK/final-source-preflight" --preflight-only
python3 -B "$REPO/Solutions/RHFrontier.v1/pv/final/reproduce.py" \
  --repository "$REPO" --context "$WORK/generic-context.json" \
  --population-sources "$WORK/numerical/population-updated/sources" \
  --out "$WORK/final-source-proof" --workers 4
```

This conservative public route recompiles all 2,393 application modules from
source, including numerical modules already compiled by the data-producing
pipeline. It accepts **no application-object input**. The actual campaign's
combined replay instead uses byte- and transitive-source-matching objects from
its independently fresh current-study component runs and the concurrently
running full population proof. Its final aggregate is accepted only after the
actual full 1,824-module population replay terminates successfully. Those are
separate execution descriptions; a small public-driver test is not a claim
that this second monolithic 2,393-module route was also executed.

`--root MODULE` selects a bounded transitive subset and always produces a
**scoped** receipt. For example, `--root CanonicalBRNorm` replays the generic
Poisson norm identity and its canonical interface, without claiming the final
campaign or numerical source programs were all replayed. Such a scoped proof
requires an admitted bounded noSwap cgroup of at least 64 GiB. Preflight needs
no proof cgroup and explicitly claims no proof acceptance.

## Evidence and trust

Each compiler invocation records the exact command, source/object/log/time
hashes and return code. `RESULT.json` is published atomically only after the
selected graph has compiled and the original source identities are rechecked;
failed runs retain `FAILURE.json` and partial evidence. Acceptance uses explicit
checks and strict JSON parsing, including under Python `-O` and `-OO`.
Only the configured generic Lean libraries are on the initial import path.
No source-association or compiler completion message alone establishes the
separate C-source execution chain; retain and inspect those numerical receipts
and the selected theorem's dependency audits.

Lean kernel and pinned generic software/runtime correctness, the documented
restricted source-language execution model, C compiler/libc/OS interfaces and
hardware remain the stated trust boundary. This is not a verification of all
ISO C/C++ or of the compiler or operating system. New 205-point/occupancy and
other kernel postprocessing results keep their separate classification; source
state provenance does not relabel a kernel checker as a new C program.

Keep sources, statements, hashes, receipts and accepted proof evidence. After a
successful independent replay, only previewed, byte-verified regenerable
experiment-owned source/CSV copies, temporary arrays and redundant caches are
cleanup candidates. Never delete the sole required reproducibility input or
accepted evidence merely to meet a storage estimate.

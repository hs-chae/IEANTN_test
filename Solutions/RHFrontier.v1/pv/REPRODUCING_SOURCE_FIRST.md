# Reproduce the source-first numerical experiments

Start from the complete research checkout, including its older `Solutions/`
programs. All commands below resolve inputs from that checkout. No task-machine
`/data/...` directory, application `.olean` cache, stored prime list, FFT CSV,
or previously accepted numerical answer is required.

The entry point is `reproduce_source_first.py`. Choose `moments`, `psi`,
`population-standalone`, `population-updated`, or `all` with `--experiment`.
`preflight` validates the exact source inventories and pinned generic libraries;
`c` builds and executes the actual numerical source at O0/O2/O3 and with UBSan;
`proof` and `all` additionally regenerate correspondence candidates, numerical
trace data and every application proof module in the selected inventory. A C
run or successful preflight alone is not source-first PV.

The later campaign consumer/canonical-node delta is a separate mathematical
replay maintained in `../reproduction`. These numerical replays must be composed
with that final pinned delta before claiming the final campaign theorem set was
reproduced. The standalone population line and full updated envelope are
separate scopes; standalone success does not replace full-envelope verification.

## Dependencies and a clean generic context

Use Linux x86-64, Python 3 (including Python 3.10 for the unchanged N24 generator),
GCC, Git, `prlimit`, GNU `time`, and the pinned Lean 4.34.0-rc2 toolchain.
The bootstrap validates the exact compiler hash
`e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`
and all eight generic dependency commits. The pins are recorded in
`Solutions/RH080Next.v1/reproduction/bootstrap_context.py`; a different compiler
or dirty/wrong generic dependency is rejected.

Set these paths to your checkout and fresh experiment-owned output locations:

```sh
REPO=/absolute/path/to/the/research-checkout
WORK=/absolute/path/to/fresh-experiment-output
LEAN=/absolute/path/to/lean-4.34.0-rc2-linux/bin/lean
mkdir -p "$WORK"
python3 -B "$REPO/Solutions/RH080Next.v1/reproduction/bootstrap_context.py" \
  --fetch --workspace "$WORK/generic-dependencies" --compiler "$LEAN" \
  --output "$WORK/generic-context.json"
```

The dependency workspace must be outside the mathematical checkout. It fetches
only pinned generic libraries; all application modules are compiled from source
by the experiment scripts. An already available pinned generic context can be
passed instead and is revalidated. Generic compiler/runtime/library correctness
remains part of the stated infrastructure trust boundary.

## Preflight and actual C execution

Every output path must be fresh. Receipts are never overwritten.

```sh
python3 -B "$REPO/Solutions/RHFrontier.v1/pv/reproduce_source_first.py" \
  --repository "$REPO" --context "$WORK/generic-context.json" \
  --out "$WORK/preflight" --experiment all --mode preflight
python3 -B "$REPO/Solutions/RHFrontier.v1/pv/reproduce_source_first.py" \
  --repository "$REPO" --out "$WORK/c-runs" --experiment all --mode c
```

The moment program must print, on separate lines, `24097054823626`,
`12606933720564`, and `10967102019662`. The finite-psi program must print `0`.
The v3 population FFT must print `1681334247971481155`. Source and binary hashes,
compiler version/command, actual output and execution time are preserved.
The programs compute these outputs; the proof pipeline does not merely check
an unverified hardcoded answer.

## Full source proof replay and resources

Run the proof command inside an **experiment-owned cgroup v2** with bounded RAM,
no swap, adequate CPU time and disk, and a supervisor that preserves host
resources. The scripts reject unbounded/default process groups for proof runs.
The finite-psi replay requires an admitted 300 GiB group; the moment replay
accepts 64–300 GiB, and population requires at least 64 GiB. The actual finite-psi
source execution proof used about 191 GiB compiler RSS, so 4 GiB is insufficient.

Before admitting a 300 GiB run, independently check that at least 1 TiB of RAM
is genuinely available; at least 1 TiB of free disk separately authorizes up to
300 GiB total scratch. Preserve at least 256 GiB of host RAM and account for
other experiments. Disk capacity is not evidence of RAM availability. A smaller
justified run can use its own smaller bound when available RAM exceeds that
bound plus the host reserve. The full N24 recipe needs approximately 15.2 GB of
regenerated CSV sidecars, additional source/object space, and several hours.
The accepted host supervisor permits up to 192 GiB owned full-envelope scratch
and six hours; these are planning bounds, not measured consumption.

For example, after resource admission, an available user systemd manager can
create a bounded scope. Keep the output directory on experiment-owned storage:

```sh
systemd-run --user --scope \
  -p MemoryMax=300G -p MemoryHigh=300G -p MemorySwapMax=0 \
  python3 -B "$REPO/Solutions/RHFrontier.v1/pv/reproduce_source_first.py" \
    --repository "$REPO" --context "$WORK/generic-context.json" \
    --out "$WORK/full-proof" --experiment all --mode proof --workers 2
```

This command is an execution example, not a replacement for the host admission,
time/disk supervision or measurements described above. The scripts record
per-compiler GNU-time peak RSS. Cgroup `memory.peak` is recorded when the host
exposes it and otherwise is explicitly null; sampled memory is a lower bound,
not an invented exact peak. OOM counters and failures remain in the receipts.

The fixed manifests specify exact application inventories:

| Experiment | Modules | Regenerated numerical sidecars | Final typed audit |
| --- | ---: | ---: | --- |
| Signed affine moments | 27 | none | 10 roots, 7 edges |
| Finite psi on [101,12000] | 28 | none | 9 roots, 7 edges |
| Population standalone line | 723 | 68 CSVs | 13 roots, 7 edges |
| Population updated envelope | 1824 | 1005 CSVs | 13 roots, 9 edges |

Population regenerates both the new N17 trace and the inherited original Fap
N17 trace. The full envelope also runs the unchanged N24 producer with stages24,
chunk-log13 and pairs-per-module524288, then its existing compact source-only
proof transformer. Generated source/CSV hashes must match the inventory before
compilation. Source groups keep colliding old/new CSV basenames distinct.
The final audit checks the complete selected theorem axiom closures and actual
source-output dependencies. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed; native-assisted mutation regression modules are outside these cones.

## Mathematical scope and remaining trust

The moments reproduce the same original Fap input and certify signed second,
signed fourth and absolute sixth moments. The finite-psi result proves
`|psi(x)-x| <= .8033 sqrt(x)` for every real `101 <= x <= 12000`, including both
endpoints. Its strongest published absolute comparison on this overlap is
Büthe's .81 (equation6.2), giving a .82716% coefficient improvement; it does not
improve the paper's separate .8 directional bound.

The population v3 program justifies the changed-input Fourier norm cap
1.681335 with the necessary 100ulp error allowance, and the standalone line
`.9438 + 1.1199 alpha`. The earlier two-limb sentinel and 20ulp candidate remain
historical failures/insufficient budgets, never accepted norm providers.
The actual C source, independent supported grammar/AST correspondence, formal
uint64 execution, output-to-real numerical specifications and final ANT
consumers are connected. This does not claim semantic adequacy for all C/C++ or
CUDA, verification of GCC, correctness of the Lean compiler/kernel/runtime, or
verification of OS/hardware. The selected fixed-input interpreter/refinement
scope and all existing mathematical premises remain explicit. The matched
kernel controls establish the same mathematics without the new provenance
layer; no mathematical advantage caused merely by verification is asserted.

## Receipts, failures and safe cleanup

A successful experiment has a final `RESULT.json`, exact source/manifest/binary
hashes, execution receipts, per-module compile commands and source/object/log
hashes. `FAILURE.json` and partial module receipts are retained when a pipeline
fails. A supervisor's zero exit alone is not mathematical acceptance: check the
experiment's exact final status and complete typed audit.

After checking successful regeneration and final results, compress/preserve the
receipts, source snapshots, proof artifacts and exact manifests. You may remove
only the corresponding experiment-owned regenerable `candidates/` directories
and duplicate generated CSV copies under that output's `sources/` tree after
verifying their hashes against the manifest and the deterministic regeneration
recipe. Do not delete locked research inputs, original source programs, accepted
proof artifacts, irreplaceable certificates, the sole reproduction copy, or any
unrelated directory. These scripts perform no automatic deletion.

# Reproduce the preparation checks

Use a disposable Linux x86-64 clone with its full Git history and a new external scratch location. Fetch the owner fork's research refs, including qrh-2pv_B and experiment/e1-frozen-evidence. Work from the preparation branch containing these scripts. The scientific payload is commit `a35c1ee8cc6c648379b3c0cbe5c854f438dc5795`. Later coordinator files are outside that tree. Keep the toolchain pinned. Use Python 3.11 with PyYAML, GCC, Git, Elan, Lake and the Linux offline namespace facilities needed by the original capsules. The source-cold replays require the pinned Lean executable and matching public library objects. A separate system Python 3.10 is used by the historical LCM namespaces. See [pins](pins.json) and each capsule's build contract.

Run the following from the clone. Never run on a valued working tree. The scripts use fresh output directories, and the graph stage can regenerate files.

```sh
set -eu
N=$PWD
S=$N/EXPOSURE_BUILD_RECEIPTS
W=$(mktemp -d)
lake exe cache get
python3 -I "$S/ledger.py" "$N" "$W/ledger.gz" "$S/ports2.json"
python3 -I "$S/graph.py" "$N" "$W/graph.gz"
python3 -B -I "$S/classify.py" "$N" "$W/triage.gz"
python3 -I "$S/index_archives.py" "$N" "$W/archives"
python3 -I "$S/replay.py" "$N" "$W/run" init
python3 -I "$S/replay.py" "$N" "$W/run" ports --jobs 5
python3 -I "$S/replay.py" "$N" "$W/run" lcm --jobs 14
python3 -I "$S/replay.py" "$N" "$W/run" primary
python3 -I "$S/replay.py" "$N" "$W/run" ram-init
python3 -I "$S/replay.py" "$N" "$W/run" analytic --jobs 6
python3 -I "$S/replay.py" "$N" "$W/run" packed --jobs 6
python3 -I "$S/replay.py" "$N" "$W/run" vector --jobs 4
```

The long-running commands above are also the continuation procedure for pending components. Run them separately as needed. LCM has an independent public bootstrap in [its README](../Solutions/LCMSourcePV.v1/README.md). The wrapper resolves symlinked library paths for the namespace. Cli is pinned but its unused cache can be absent. The Ramanujan drivers require their original resource checks and may pause dispatch under host pressure. Use `--cpus` with a comma-separated set of allowed CPUs to pin a job. The default takes permitted local CPUs. Heavy replays here used separate object roots and core sets. Run shared Lake builds serially. A cold application replay permits only the matching public generic caches. Do not use a previous application build as a substitute.

The following command is expected to surface the unresolved metadata and receipt issues documented in [graph-open.json](graph-open.json). Never mask the exit status.

```sh
python3 -I "$S/replay.py" "$N" "$W/run" graph
```

## Evidence

* `preparation.jsonl.gz` hashes the complete scientific commit. Each row gives path, Git mode, Git blob, byte length, SHA-256, origin commit and origin kind. The uncompressed digest is in the root [source record](../EXPOSURE_BASELINE_SOURCES.json). For a working overlay, the origin is its parent commit. The new scientific commit carries the actual imported bytes. The donor whitespace is retained to preserve identities. The initial live remote contained 19 refs, unchanged at the second prepublication check.
* `ports2.json` contains exact donor paths, hashes and transformations. The graph record includes declaration identifiers and a transitively closed list of declared prerequisites for every conclusion. These edges are independent of the prover's axiom inventory. Never treat an index as a proof. For program sources and execution identities, use the solution locks, not just the metadata.
* To reconstruct all 8,153 files of the vector solution run `python3 -I "$S/materialize_vector.py" "$N" "$W/standalone"`. The 7,475 reused files are byte-identical to their MomentPNT counterparts. The duplicate toolchain pin remains local to satisfy the graph validator. Run the source package from the reconstructed directory.
* `archives.json` indexes the top-level source containers. The archive script reconstructs the member ledger. Its uncompressed digest is in the source record. Nested archives require separate inspection. The ledger is informational and grants no permission to unpack untrusted content in a worker.
* `paths.jsonl.gz` is triage of every scientific path for both policies. The predicates are in `classify.py`. They flag candidate paths and byte patterns and can over- or under-identify mixed material. No list is approved. To repeat the graph-only test use `python3 -I "$S/probe_exclusion.py" "$N" "$W/core" "$S/graph.json.gz"` followed by `(cd "$W/core" && lake build IEANTN)`. The scratch build has a dependency link that must never enter a worker image.
* `lcm-*.json` contains per-module identities, execution results and hashes linking the outer run, three strictly validated receipts and proof producer. Source packages retain their own exact semantics and consumer contracts. Read `budget.json`, `GapAudit.txt` and `LcmAudit.txt` for the additional checks. `checks.json` gives GNU time measurements. Maximum process RSS is not simultaneous aggregate memory. Timing, absolute paths, host binaries and logs need not hash identically on another machine. Compare the mathematical statements, source bytes, exact output data, axiom reports and acceptance predicates.
* `access.json` records neutral probes only. The controller, conversations and credentials remain outside the mathematical checkout. Distinct trial and reviewer receipts are required later.

## Papers

Use PyMuPDF 1.27.2.3 and run `python3 "$S/corpus.py" "$S/catalogue.json" "$W/papers"`. Pass one or more directories of existing authentic PDFs as additional arguments to avoid re-downloading them. Match the catalogue filenames. The primary PDF digest, text digest and page count must match. A failed download or changed version requires recovery of the pinned bytes. Some original hosts may restrict access. Both source archives include the primary14 paper set. The catalogue reconstruction has been checked from authenticated local originals. A fresh online download from every host is not claimed. Do not publish private papers or infer a mathematical source audit from a PDF hash.

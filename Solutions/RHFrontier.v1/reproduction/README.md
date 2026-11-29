# Resource-controlled clean reproduction

Use `prepare_bounded_run.py` to prepare an owned resource-supervisor command.
It adapts the project's existing pinned quiescent guard and never claims a
mathematical proof or source-first PV result. Mathematical acceptance comes from
the separate source/proof program's own checked receipt.

Run the adapter with a Linux Python providing `os.pidfd_open` and
`signal.pidfd_send_signal`, such as the tested `/usr/bin/python3`. This is checked
before preparing state or launching a job. Native numerical programs may use a
separate pinned Python environment, supplied as the child executable.

The300GiB profile requires **at least1TiB genuinely available RAM**.
The64/128GiB profiles require respectively320/384GiB available, preserving a
256GiB host reserve beyond the selected cap. The earlier128GiB/1TiB threshold
was a conservative coordinator policy, not an owner restriction; its original
refused admissions and OOM record remain preserved. Free disk is checked independently against 1 TiB. MemorySwapMax is zero.
The runtime guard enforces the study-wide 288 GiB scratch margin and the selected
owned-workspace limit, up to 192 GiB, with complete inode-deduplicated `du` scans.
It records snapshots rather than inventing an unavailable instantaneous peak.
Already-owned files are counted in the total and not reserved twice on resumption;
accepted prefix files must remain immutable. No cleanup is performed by this tool.

Choose CPUs that preserve host/other-process resources. The example's 0-3 mask
is a placeholder to replace with an appropriate available set. Taskset enforces
actual child affinity; AllowedCPUs is also recorded. Generic kernel helper
threads may have separate affinity behavior, which is not an exclusive-host claim.

```sh
REPO=/absolute/path/to/research-checkout
WORK=/absolute/path/to/new-owned-study
CONTEXT=/absolute/path/to/validated-generic-context.json
mkdir -p "$WORK"
/usr/bin/python3 "$REPO/Solutions/RHFrontier.v1/reproduction/prepare_bounded_run.py" \
  --repository "$REPO" --root "$WORK" \
  --workspace "$WORK/proof-output" --state "$WORK/control" \
  --name rh-frontier-local-reproduction --cpus 0-3 \
  --memory-gib 64 --workspace-gib 12 --deadline-seconds 1800 \
  --pin "$REPO/Solutions/RHFrontier.v1/pv/final/reproduce.py" \
  --execute -- /usr/bin/python3 \
  "$REPO/Solutions/RHFrontier.v1/pv/final/reproduce.py" \
  --repository "$REPO" --context "$CONTEXT" \
  --out "$WORK/proof-output" --root CanonicalBRNorm
```

For the full frozen numerical/mathematical pipeline, select `--memory-gib 300`,
`--workspace-gib 192` and sufficient CPU/deadline, and supply the corresponding
numerical reproduction command from `../pv/REPRODUCING_SOURCE_FIRST.md` or the
versioned final-mathematics README. The inherited finite-psi proof leaf requires
about 191 GiB compiler RSS; the 4 GiB restriction is inappropriate for it.
Source preparation, data regeneration, C execution, kernel proof and official
Comparator acceptance are separate stages. Preserve each actual receipt.

Omit `--execute` to prepare and inspect the exact systemd argv, generated guard,
source pins and resource policy. Preparation does not launch a process. With
`--execute`, the tool starts the owned unit and reports its name; this is **not
completion**. Inspect `SUPERVISOR.json`, the actual child's `RESULT.json`, compiler
logs and theorem/axiom audits. An admission failure does not establish a mathematical
failure. A planned checkpoint is recorded as a separate resource epoch.

The actual child's data/output directory belongs in `--workspace`; the separate
small supervisor state directory belongs in `--state`. Charging a small report
job for the entire shared proof-work directory is incorrect accounting. Both
paths must lie strictly inside the owned study root and must not overlap.
Use fresh output/state names: the tool and accepted proof drivers reject overwrite.

The explicit wall deadline may be1..86,400 seconds. The adapted inner guard and
the outer CLI enforce the SAME bound; the inherited two-hour bound is replaced
at its exact pinned source fragment. A24-hour ceiling permits substantial clean
source rebuilds while retaining a finite supervised run. It does not reserve RAM
or scratch beyond the independently admitted limits. Choose a shorter bound for
small scopes. Resumable versioned final replays preserve validated completed
modules under separate resource epochs; a deadline stop is not proof acceptance.
Linux cgroupv2 and a functioning user systemd manager are execution prerequisites.

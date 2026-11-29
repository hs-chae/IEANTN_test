# Reproduce the population experiment with explicit module identities

Use `reproduce_source_first_v2.py` for the current source-first numerical study.
It selects the corrected manifests by default. The original entry points and
manifests remain available to reproduce the historical checkpoints exactly.
The original standalone723-source result is valid at its recorded source hashes.
The original full1815-source inventory had a module-name collision and did not
complete; its unsuccessful runs must not be presented as complete verification.

The corrected standalone cone contains723application modules and68CSV files.
The corrected complete updated-envelope cone contains1824application modules
and1005CSV files, including the unchanged inherited N24 FFT provider. The nine
additional inherited source modules were previously omitted because the flat
name `PopulationSourceFinal` selected the new FFT module instead of the original
scalar-population module. Five additive modules beginning `PopulationFrontier`
separate the new proof family; all original source bytes remain unchanged.

## Clean-environment reproduction

First prepare the pinned compiler and eight generic dependencies using
[REPRODUCING_SOURCE_FIRST.md](REPRODUCING_SOURCE_FIRST.md). The resulting context
must contain generic libraries only. Application proof objects are rebuilt from
source. Supply the repository and output paths explicitly; outputs must be new.

```bash
python3 Solutions/RHFrontier.v1/pv/reproduce_source_first_v2.py \
  --repository /path/to/IEANTN --out /scratch/preflight \
  --context /scratch/generic-context.json --mode preflight --experiment all

python3 Solutions/RHFrontier.v1/pv/reproduce_source_first_v2.py \
  --repository /path/to/IEANTN --out /scratch/physical-c \
  --mode c --experiment all
```

For Lean proofs, execute the same entry point inside an admitted owned cgroup
with swap disabled. Check available RAM and disk separately and preserve host
resources. The finite-psi replay and full population replay require the documented
high-resource policy;12parallel population compilers require an actual300GiB
memory cgroup. The source-first program's inputs and algorithms do not depend on
the selected number of compiler workers.

```bash
python3 Solutions/RHFrontier.v1/pv/reproduce_source_first_v2.py \
  --repository /path/to/IEANTN --out /scratch/full-population \
  --context /scratch/generic-context.json --mode proof \
  --experiment population-updated --workers 12
```

This regenerates both C frontends, the unchanged N17 input/FFT traces, all N24
sources and CSV data, compares their hashes with the selected source inventory,
compiles all1824application sources using only the generic bootstrap, and checks
the final13root/9edge trust audit. It also compiles and executes the actual C
program at O0/O2/O3 and with undefined-behavior checking. A preflight or successful
physical run is not a Lean proof or a completed source-first proof chain.

`--experiment population-standalone` selects the narrower723-source result with
its13root/7edge audit. It does not stand in for full updated-envelope verification.
The parent campaign's later mathematical and canonical node delta remains a
separate replay, as recorded by its own manifest and receipt.

## Continue a validated run from this study

`resume_population_source_v3.py` handles only the two pinned corrected manifests.
Its `--prior-run` arguments must identify the recorded cold runs from this study.
It rechecks the original compiler/generic context, drivers, source snapshots,
all numerical CSV hashes, and every reused successful compiler receipt, object
and log. Failed or unreceipted objects cannot enter the proof bank. A changed
module identity and all dependents are recompiled. The receipt distinguishes a
modular source-cold result from one uninterrupted fresh run.

Historical failed runs, original data, accepted proof objects and essential
receipts are retained. Large duplicate generated CSV files may be removed only
after an accepted run's reproducibility and hashes are checked, and only from
verified experiment-owned temporary directories. Do not delete the live staged
CSV tree used by an active resumed compilation.

## Trust boundary

Source-first PV links the actual C source, independent syntactic correspondence,
formal execution and arithmetic, numerical outputs and mathematical consumer.
Kernel-only controls and the newly discovered exposure inequalities are labelled
separately. The documented pinned compiler, ABI/runtime, OS/API and hardware
contracts connecting compiled physical execution with the formal model remain
trusted. No new execution axiom or successful-output premise is introduced by
this module-name repair.

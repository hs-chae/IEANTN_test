# D30: source-first program evolution

The unchanged evolved C program proves the unconditional bound
**|ψ(x) − x| ≤ 0.8032351 √x for every real 101 ≤ x < 12001.**
Its full source execution, all 120 fixed execution blocks and mathematical consumer
have been checked in a fresh 28-module Lean build, using generic libraries only.
There are no native execution axioms, new axioms or `sorry` in the selected closure.

This is **posthoc verification**. The original controlled exposure stopped after
five source blocks. That censored primary outcome has not been relabeled.

## What changed

| Actual program | Previous program | D30 evolved program |
|---|---:|---:|
| Integer log scale | 1,000,000,000 | 1,000,000,000 |
| Residual Taylor terms, including the linear term | 14 odd terms | 2: linear + cubic, with 8 binary-mantissa anchors |
| Directed width per log, in integer units | 896 | 320 |
| Encoded endpoint rounding divisor | 1,000,000 | 100 |
| Proven coefficient | 0.8033 | 0.8032351 |
| Checked source loop | n = 2,…,12000 | n = 2,…,12000 |

The actual C source is [finite_psi2.c](finite_psi2.c). Its hash is
`f08af46f52cf31a8132b001e6ae4651d5f9d386353d01fa461078d1e5ab3a234`.
Original code, manually proposed ASTs, exact parameters, proof statements,
120 source-block declarations and proposal generators are preserved byte-for-byte
in [locked-inputs.tar.gz](locked-inputs.tar.gz). The archive contains source only,
not proof objects or private conversation transcripts. Absolute paths in archived
provenance records describe historical runs; they are not required at runtime.

## How the C computation reaches the theorem

`Psi2.Run.goodStep` checks the actual AST loop guard and cell-body execution,
including agreement with the independently specified `addEntry` ledger update,
and the mathematical endpoint predicate. `chunk_spec` and `extend` propagate the
same 120 checked source blocks into `all_cells`; `result` uses those cells for the
actual Chebyshev function. A generic endpoint transfer proves the whole real
interval. This is not a sampled-grid inference or an unrelated provenance tag.

The separate source syntax theorem relates a declarative lexer, independent
expression/statement grammar and preprocessing relation to the actual AST. Its
conclusion is stronger than equality of token lists. The final API also proves
actual main output `[0]` through the source-defined numerical call.

## Lean API and Lake preparation

[lean/D30SourceFinal.lean](lean/D30SourceFinal.lean) exports:

- `RHFrontier.D30.Source.source_correspondence`;
- `RHFrontier.D30.Source.main_output`;
- `RHFrontier.D30.Source.psi_08032351` on exactly 101 ≤ x < 12001.

Before a Lake consumer imports this API, materialize its 11 generated main modules:

```sh
python3 Solutions/RHFrontier.v1/pv/d30/prepare_lake.py
```

This writes ignored source files under `pv/d30/lean`, never `.olean` files. The
original archived bytes stay fixed; derived sources add a copyright header where
missing. The shared libraries supply the existing 12 generic application helpers.
The optional sharper bound and all-input log theorem are not imported by this API.
Exact generated module names and hashes are recorded by the generator.

## Reproduce from source

Use Linux with user namespaces, the tested Ubuntu 22.04 system C/Python runtime,
GCC 11.4, Python 3.10, and the pinned Lean 4.34.0-rc2 generic bootstrap. Compiler
hash and all eight generic dependency commits are in [PROVENANCE.json](PROVENANCE.json).
Produce the validated generic context using the project's
[generic bootstrap instructions](../REPRODUCING_SOURCE_FIRST.md).
The bundled offline executor is the exact previously used generic executor.

```sh
python3 Solutions/RHFrontier.v1/pv/d30/reproduce.py \
  --context /path/to/validated-generic-context.json \
  --out /path/to/fresh-owned-d30-run
```

The command checks and extracts the source archive, rebuilds every application
module, regenerates the four unchanged source-block shards, executes actual C
builds at O0/O2/O3/UBSan, audits the exact seven selected theorem types and standard
axioms, verifies every main execution leaf and the source/math dependency chain,
and regenerates the original AST and numerical trace proposals in normal,
`-O` and `-OO` Python modes inside the offline worker. The untrusted proposal
scripts are not acceptance gates: their results must exactly match the locked
source, and Lean independently verifies the generated source and numerical facts.
No previous application proof object is imported.

Use `--preflight` for archive/source checks or `--prepare` to stage exact proof
sources and the portable offline runtime specification. Neither means the proofs
have been accepted. Run substantial proofs with the reviewed resource guard and
adequate host reserves; do not impose the obsolete 4 GiB cap. The completed run
admitted 300 GiB/noSwap after independently checking at least 1 TiB available RAM
and free disk. Actual resource use is reported separately from that ceiling.

The original full 28-module source-cold run is accepted. Public preparation in
normal/`-O`/`-OO` produces identical 28 source files and identical worker bytes;
the public runtime's C and regeneration routes are checked separately. The public
runtime removes two unused predecessor Python-package mounts. These packaging
checks are distinguished from the accepted full compiler replay.

## Other conclusions and limits

The optional `Psi2.Verified.source_log_spec` is proved for every integer 2…16383.
The optional bound **0.80323487 √x on 17 ≤ x < 12001** and the lower obstruction
**0.8032348659** are kernel-only mathematical results. They are not outputs of the
C program and are not called source-first PV. Other kernel-only comparators are
reported separately; this package establishes no exclusive PV mathematical gain
or best-known-result claim.

Matched posthoc timings use unchanged old/new source bodies, the same compiler,
options, thread count, domains and repetitions, seven counterbalanced pairs and
volatile function pointers preventing pure-call hoisting. The measured whole
pipeline speedup was 1.36× at O2 and 1.18× at O3; dense log evaluation was 14.47×
and 8.23× respectively. Endpoint precision also changed, so the whole-pipeline
improvement is not attributed solely to the log term count. Timing is diagnostic,
not a mathematical premise or a primary experimental outcome.

The proof covers the actual scalar-C fragment and its fixed supported input ranges.
Checked successful arithmetic certifies no wrap there. Generic Lean libraries,
the Lean kernel, the C compiler/runtime, successful unsigned-decimal `printf`,
OS/API and hardware contracts remain trusted. No full ISO-C semantic adequacy
theorem, verified compiler or physical register-state dump is claimed.

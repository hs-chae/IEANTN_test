# ASL translation replay

The previously interrupted StageBranch compiled and its cumulative dependency/axiom audit passed. The stage mode, permission, descriptor-update and physical page-table projections now feed instruction fetch, stores and first return. The current scope and the original interpreter's uninitialized AF/AP discrepancy are documented in RESULT.md.

Run the cumulative proof from this directory with an empty output directory. The verifier regenerates the licensed inputs from the pinned local artifacts and checks the kernel dependency reports.

```sh
ASL_PREDECESSOR=/tmp/isa-orch1-predecessor-1213 \
ASL_LEGACY=/tmp/lcm-lang-asli-1213 \
ASL_HERD=/tmp/lcm-asl-herd \
ASL_SYSREG=/tmp/jason-fp-SysReg-2019-12.tar.gz \
ASL_MATH_ENV=/tmp/isa-audited-full-1213/transfer-env \
ASL_OUT="$(mktemp -d)" bash verify.sh
```

For a focused rebuild in this environment, use `/tmp/asl-ports-run -o /tmp/asl-ports-objects/AslClosure/StagePort.olean AslClosure/StagePort.lean` after compiling its dependencies. For the native historical descriptor-update experiment, run `LD_LIBRARY_PATH=/tmp/lcm-lang-opam-1213/lang/lib/z3 python3 evidence/descriptor-update/replay.py /tmp/isa-orch1-predecessor-1213/baseline/source/xml/shared_pseudocode.xml /tmp/lcm-lang-asli-1213`.

The checked entry and complete repeat body use the actual TCR, TTBR, cache, permission, MPAM and physical-memory consumers. For the original language discrepancy, run `LD_LIBRARY_PATH=/tmp/lcm-lang-opam-1213/lang/lib/z3 python3 evidence/table-repeat/replay.py /tmp/lcm-lang-asli-1213`. The native source probes produce 2, 1 and 13. The published EAC1 and historical ASLi traces differ at the first table descriptor. Frozen object roots and manifest hashes are recorded in `evidence/clean-replay.json`. The latest verified consumer is 3c8d698a; the outstanding work concerns the original post-loop TLB return, including the historical early-fault return and the until-true completed leaf.

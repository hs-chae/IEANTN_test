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

The checked entry and complete repeat body use the actual TCR, TTBR, cache, permission, MPAM and physical-memory consumers. For the original language discrepancy, run `LD_LIBRARY_PATH=/tmp/lcm-lang-opam-1213/lang/lib/z3 python3 evidence/table-repeat/replay.py /tmp/lcm-lang-asli-1213`. The native source probes produce 2, 1 and 13. The published EAC1 and historical ASLi traces differ at the first table descriptor. Frozen object roots and manifest hashes are recorded in `evidence/clean-replay.json`. The mapped tick now takes its physical address, protections, guarded-page bit, attributes and descriptor-update flags from the original walker's parsed post-loop return. The historical upper access-flag fault and the until-true leaf use the same evaluator. Both policies now share the source-validated complete procedure, including the original prologue and base-fault guard. The native full walker and stage caller can be rerun with the command below. On the original policy the walker returns Fault_AccessFlag; its stage caller then fails at the uninitialized AF guard. The corrected leaf retains CnP=0.

Run the native stage and complete walker checks from this directory.

```sh
LD_LIBRARY_PATH=/tmp/lcm-lang-opam-1213/lang/lib/z3 python3 evidence/walker/replay.py \
  /tmp/isa-orch1-predecessor-1213/baseline/source/xml/shared_pseudocode.xml /tmp/lcm-lang-asli-1213
```

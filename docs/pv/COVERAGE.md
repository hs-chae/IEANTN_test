# Coverage matrix

The matrix has one row per application or theorem route and one column per design that actually differs. The remote
has eleven `research/*` branches. Ten form one linear chain, and `research/qrh-pv-synergy-20261114` joins it through the
merge `6cdf6539`. All eleven are ancestors of V1, so they share column V1. The evidence was read on
2026-12-21 from commit `a35c1ee8` (V1), `3cdfef1` (V2), `goldbach_pv` `931107a` (V3) and `binary` `7a484d3` /
`binary-isa` `8c81712` (V4).

Columns:
- **V1** = this branch (base `a35c1ee8`);
- **V2** = `qrh-2pv_B`;
- **V3** = `hs-chae/goldbach_pv`, `research/goldbach-gpu-semantics`;
- **V4** = `binary` / `binary-isa`.

Cell entries:
- "–" means absent.
- "ported" means the code is in V1 but some evidence or study material stayed in the other branch.
- The counts give designated justifications in V1, from `scripts/ieantn.py`'s metadata.

| Application | V1 (recommended) | V2 | V3 | V4 |
|---|---|---|---|---|
| FKS2 constants and Table 4 | `FKS2Numerics.v2`–`v7`, `FKSComputationLed.v1`, `Table4Evolution.v1`; 8 conclusions `native_decide` with build records; consumers in `FKS2.v4`/`v5`/`v7`/`v9` | same solutions plus native-assisted evidence records (`pv-evidence/`, 64 records) and controls | donor of `fks2.c` and `sum.c` (`hs-chae/fp`, `3b3205d`) | – |
| QRH moment, ψ → θ → π | `MomentPNT.v1` (6 conclusions, `workflow-cannot-run`), `QRHCH2.v3`–`v6`, `QRHPropagation.v1`–`v3`, `CH2.v5`–`v10`, `SourceVectorPNT.v1` (`none-yet`) | `QRHCH2`, `QRHPropagation`, `QRHGlobalIntervals.v1` (ported) | – | – |
| LCM and PrimeCover | `Lcm.v1`–`v6`; `LCMSourcePV.v1` replaces `Lcm.v1`'s native steps with C-source execution; `Lcm.v4`–`v6` assume RH-smoothing inputs | `Lcm.v3` only | – | AArch64 binary of the 164-byte PrimeCover routine, proved against the Arm A64 specification; imports `Lcm.v2` |
| Ramanujan program composition | `RamanujanNumerics.v1`–`v3`, `RamanujanGap.v1`–`v6`, `RamanujanSourcePV.v1`, `ScopedWinnerA.v1`, `Winner*A.v1` | forward program A → π window → program B pilot (`pilots/agentB-calibration`, not ported), `RamanujanGap.v3` | – | – |
| Explicit PNT and prime gaps | RH frontier: `RHPrimeCounting.v1`–`v7`, `PrimeInterval.v2`–`v5`, `RHFrontier.v1` and others; 111 conclusions `lean-noncompliant`, 4 `lean-comparator`; `PrimeGapTable.v1` asserted | QRH global prime intervals (ported as `QRHGlobalIntervals.v1`) | – | – |
| Goldbach C/CUDA | `GoldbachCountNumerics.v1.count_128_on_window` = `numerical`; `Goldbach.v1` (`lean-comparator`); `Goldbach.v2`/`v3`, `RHLocalGoldbach.v1` (`lean-noncompliant`) | – | a Lean model of the compiled H100 count128 binary implies `count_128_on_window`; `Cert.window_count_ieantn` proves the same statement by a kernel-checked certificate. Its `Conclusions.lean` is byte-identical to V1's | – |
| FFTW / CPU binaries | – | – | – | scalar FFTW process proofs in `binary-isa/isa_research`; no IEANTN consumer found |

## The three questions, per row

**Where the computation is represented.** There are three forms, sometimes combined.

- **(i) A computation record in the node metadata.** The node's `computation.files` lists the program path and sha256.
  This covers FKS2Numerics v2–v7, RamanujanNumerics v1/v2 and DudekPlattNumerics.
- **(ii) A solution package that carries the source and its Lean model.** Node conclusions import it through
  `Solution.lean`. This covers MomentPNT, LCMSourcePV, RamanujanSourcePV and the RH packages.
- **(iii) A separate repository.** This covers Goldbach (V3) and the AArch64 PrimeCover binary (V4). The network never
  imports a separate repository.

**What was checked.**
- **FKS2 and Ramanujan numerics.** The source program is executed in a Lean model of the C fragment. Finite facts use
  `native_decide`, and build records list the native axioms.
- **MomentPNT.** Its authors report standard axioms on a 4,486-module parent. No build record exists here.
- **LCM, Ramanujan and RH source-first packages.**
  - Each package ships a source replay with recorded receipts.
  - The 384 conclusions without `reason` have no local build record.
  - See [VERIFICATION.md](VERIFICATION.md) for what was rebuilt on 2026-12-21.
- **Goldbach (V3).**
  - Clean builds, an audit of 1,921 theorem names and 12 review passes.
  - The kernel-checked window certificate is class (c), separate from the model-relative binary route.
- **V4.** The project's own replay needs `qemu-aarch64`, which this machine does not have.

**What is assumed.**
- **Mathematical premises are explicit hypotheses of the theorems.** Examples:
  - `FKS2Numerics.v5` assumes `QRHCH2.v5.psi_refined_bound` and `FKS2.v6.table4_anchor_300`;
  - `Lcm.v4` assumes `RHSmoothing.v1.box_psi`;
  - the RH frontier assumes RH;
  - the QRH routes assume QRH (`OpenAIQRH.v1`).
- **Lean axioms.** All routes use the standard three. The FKS2 and Ramanujan numerics add `Lean.ofReduceBool` through
  `native_decide`.
- **Program semantics.** The restricted C fragment of each model is assumed, never arbitrary ISO C or GCC. V3 assumes
  the host C, CUDA runtime and native timed models. V4 assumes the Arm A64 specification.
- **Hardware.** Recorded device runs (Goldbach on the H100) are tested only.
- **Citations.** Literature nodes (`literature` justifications) are cited, not proved.

## Subsumption

Commit ancestry (`git merge-base --is-ancestor`) gives one chain:
`research/lcm-source-first-pv-20261112` → `d01-d02-repair-rerun` → `ramanujan-source-first-pv-20261119` → `rh-nl-vs-ieantn`
→ `rh-full-network` → `rh-octic-full-network` → `rh-one-prime-network` → `rh-080-pv-estimates` → `rh080-primal-dual` →
`rh-frontier-prime-gaps-pnt-pv-20261128` → merge `6cdf6539` (with `research/qrh-pv-synergy-20261114`) → `a35c1ee8` →
`exposure_test`.

So V1 contains every research branch by history. By content, its 200 solution directories include every solution
directory of all eleven research branches, of `qrh-2pv` and `qrh-2pv_B`, and of `exposure_test`, which has the same 200.
A few files inside shared directories differ from `qrh-2pv_B`; [PROVENANCE.md](PROVENANCE.md) lists them.

Exceptions:
- `qrh-2pv` / `qrh-2pv_B`, `binary` / `binary-isa` and `experiment/e1-frozen-evidence` are not ancestors. Their content is
  partly ported (V2) or absent (V4).
- The local-only `research/buthe-source-first-pv-repair-20261129` adds `ButheRepair.v1` on top of the frontier. It is not
  in V1.

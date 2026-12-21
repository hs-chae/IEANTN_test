# Program-verified results in IEANTN: start here

This checkout is the recommended entry point to the IEANTN program-verification (PV) work. It brings together, in one Lean
tree, the verified C programs, their Lean models and proofs, and the IEANTN conclusions that consume them. Korean
companion: [README.ko.md](README.ko.md).

- **Repository:** `hs-chae/IEANTN_test`, branch `ieantn_consolidation` (pushed on 2026-12-21; the local name was
  `consolidation/ieantn-pv-20261221`). [HANDOFF.md](../../HANDOFF.md) lists every related remote ref.
- **Base:** commit `a35c1ee8` on the remote branch `exposure_test`. That commit merged the research line
  `research/lcm-source-first-pv-20261112` → … → `research/rh-frontier-prime-gaps-pnt-pv-20261128` with
  `research/qrh-pv-synergy-20261114`, and it ported the alternative PV packages. The exposure-experiment commits that
  follow it on `exposure_test` are not included.
- **This branch adds documentation, one entry script and bookkeeping fixes.** It changes no Lean statement and no proof.

## Five-minute map

| Application | Nodes to read first | How the program is checked | Where the program lives |
|---|---|---|---|
| FKS2 constants and Table 4 | `FKS2Numerics.v2`–`v7`; consumers in `FKS2.v4`, `v5`, `v7`, `v9` | C source executed in a Lean model; finite facts by `native_decide` | `Solutions/FKS2Numerics.v*/` (`c/*.c`, `FKS2Table4/`) |
| QRH moment, ψ → θ → π | `MomentPNT.v1`, `QRHCH2.v3`–`v6`, `QRHPropagation.v1`–`v3`, `CH2.v5`–`v10` | C source fragments with a kernel-checked mass computation; standard axioms per the authors' build | `Solutions/MomentPNT.v1/` |
| LCM and PrimeCover | `Lcm.v1`–`v6`, `LCMSourcePV.v1` | C-source execution proofs replacing the native steps of `Lcm.v1` | `Solutions/LCMSourcePV.v1/` (sealed capsules) |
| Ramanujan program composition | `RamanujanNumerics.v1`–`v3`, `RamanujanGap.v1`–`v6`, `RamanujanSourcePV.v1` | Program A → π window → program B composition; source-first replay | `Solutions/RamanujanSourcePV.v1/`, `Solutions/RamanujanNumerics.v*/` |
| Explicit PNT and prime gaps (RH frontier) | `RHPrimeCounting.v1`–`v7`, `PrimeInterval.v2`–`v5`, `RHFrontier.v1` | Source-first PV packages; most results assume RH | `Solutions/RH*/`, `Solutions/PrimeInterval.v*/` |
| Goldbach C/CUDA | `GoldbachCountNumerics.v1` | Recorded here as `numerical`; the Lean proofs live in `hs-chae/goldbach_pv` (see [VARIANTS.md](VARIANTS.md)) | not in this tree |

Read [COVERAGE.md](COVERAGE.md) for the full matrix. For each family it answers three questions: where the computation
is represented, what was checked, and what is assumed.

## Which version to use

- **Start here (V1, this branch)** for anything in the network. It is the only tree in which all application families,
  their consumers and the computation records coexist.
- **V2, `qrh-2pv_B` (`3cdfef1`)** is an alternative design with native-assisted evidence records (`pv-evidence/`), a
  PVCore library and pilot compositions. This branch carries its solutions and scripts, but not its evidence records, its
  pilots or its 462-file design study. From a fresh checkout, use its local fix branch
  `consolidation/qrh-2pv_B-20261221`, which corrects one build target in the checker.
- **V3, `hs-chae/goldbach_pv`** holds Goldbach C/CUDA: a Lean model of the compiled H100 binary and a kernel-checked
  certificate of the IEANTN Goldbach window statement.
- **V4, `binary` / `binary-isa`** verifies the PrimeCover routine of LCM as an AArch64 binary against the Arm
  specification.

[VARIANTS.md](VARIANTS.md) gives pins, remote status, quick starts and a comparison.

## Quick start (V1)

Requirements: Linux x86-64, Git, [elan](https://github.com/leanprover/elan), Python 3.10+ with `pyyaml`, network access
for the Mathlib cache, and about 21 GB of disk for the checkout plus 8 GB for `~/.cache/mathlib` (measured). No GPU is
needed. From a fresh clone the script took 779 s (about 13 minutes) with the Mathlib files already in `~/.cache/mathlib`.

```sh
git clone <this repository or bundle> IEANTN_pv && cd IEANTN_pv
git checkout consolidation/ieantn-pv-20261221
bash scripts/pv_quickstart.sh          # cache, core build, worked example, metadata check
```

What the script does and what you should see is recorded in [VERIFICATION.md](VERIFICATION.md), together with
measured times. In order:

1. `lake exe cache get` fetches the compiled Mathlib for the pinned revision `71a80585ee` (about 8,700 files; files
   already in `~/.cache/mathlib` are reused, which is what happened in the recorded run).
2. `lake build` compiles the IEANTN core (statements, vocabulary, challenges).
3. `lake build` in `Solutions/FKS2Numerics.v5` compiles the worked example below.
4. `python3 scripts/ieantn.py build-record FKS2Numerics.v5 --conclusion numerical_pi` re-derives its build record. The record must
   say `passed`, statement equal to the challenge, standard axioms plus the listed native facts.
5. `python3 scripts/ieantn.py check` runs the repository's own metadata checks. Two sections fail, for known reasons
   listed below.

## Worked example: Table 4 transport, from C program to π bound

```
Solutions/FKS2Numerics.v5/c/fks2_table4_transport.c      the program (30-cell binary64 table, sum.c body)
        │  source tokens bound by include_str; executed in the Lean model of the C fragment
        ▼
FKS2Table4.numerical_pi            (Solutions/FKS2Numerics.v5/FKS2Table4/)
        │  finite facts by native_decide; the rest kernel-checked
        ▼
FKS2Numerics.v5.challenge_numerical_pi
        hypotheses: QRHCH2.v5.psi_refined_bound, FKS2.v6.table4_anchor_300
        conclusion: FKS2Numerics.v5.numerical_pi   (E_π(x) ≤ 5·10⁻¹⁶ for x ≥ e³³⁰)
        ▼
FKS2.v7.challenge_absolute_pi_bound   (Solutions/FKS2.v7/Solution.lean, consumes numerical_pi)
```

- **Input.** A C program with a fixed 30-element `double` table and the selected `sum.c` body from
  `hs-chae/goldbach_pv` (branch `hs-chae/fp`, `3b3205d`). Its sha256 is pinned in
  `IEANTN/Nodes/FKS2Numerics/v5/formalization.yaml` under `computation.files`.
- **Lean theorem.** `FKS2Numerics.v5.challenge_numerical_pi` proves the node's statement from two named premises. The
  source program's verified upper allowance is below 5·10⁻¹⁶, which gives E_π(x) ≤ 5·10⁻¹⁶ for all x ≥ e³³⁰.
- **Downstream.** `FKS2.v7.absolute_pi_bound` imports this conclusion. Its solution proves it from `numerical_pi` alone.
- **Trust.** The build record lists the standard axioms plus 7 native facts (`Lean.ofReduceBool`). This is the
  repository's `lean-noncompliant` tier with reason `native_decide`: the result is checked by Lean's compiler-backed
  evaluator, not by the kernel alone, and has no Comparator receipt. The C semantics is the restricted fragment the
  model defines. It is not a proof about arbitrary ISO C, GCC or hardware.
- **If the input changes.** Change one literal in `fks2_table4_transport.c` and rebuild. The pinned sha256 no longer
  matches, so `check` reports the computation as stale. `build-record` also fails, because the source-token check in
  `Program.lean` no longer accepts the program. Restoring the file restores both. This is the negative test in
  [VERIFICATION.md](VERIFICATION.md).

## Known gaps in this checkout

- **`check` fails in two sections.** Both failures are inherited; this branch does not hide them.
  - *Receipt provenance (49).* Receipts copied from `teorth/IEANTN` name that repository, not this fork. Rewriting them
    would falsify their origin.
  - *Computations and build records (384 conclusions in 102 node versions).* The research line's `lean-noncompliant`
    conclusions predate the `reason` field that `research/qrh-pv-synergy-20261114` added. A `reason` must come from a
    build record, so this branch sets none.
    - `python3 scripts/pv_reason_evidence.py` lists them with the evidence available
      ([REASON_EVIDENCE.json](REASON_EVIDENCE.json)).
    - For 219 of them, the authors' committed `#print axioms` output shows standard axioms only.
    - For 165, nothing is recorded. 37 sit in solution directories that are not Lake projects, so `build-record` cannot
      build them; their packages' own replay scripts can.
    - Close one with `python3 scripts/ieantn.py build-record <Node>.<version> --conclusion <conclusion>`.
- **Upstream compatibility.** The fork base is `teorth/IEANTN` `ef21db9b` (2026-10-30). Upstream has 779 commits since.
  No upstream merge is attempted here.
- **Heavy replays.** The LCM, Ramanujan and RH-frontier packages ship their own sealed-source replays (namespaces, pinned
  Clang, hours of CPU). Each package README gives the command. [VERIFICATION.md](VERIFICATION.md) separates what was
  rebuilt here from what earlier receipts report.
- **Physical execution.** Program correctness under a model is not evidence of what a physical run computed. Recorded
  device runs (Goldbach H100) are tested, not proved.

## Where things came from

[PROVENANCE.md](PROVENANCE.md) gives the inventory of repositories, branches and checkouts inspected on 2026-12-21, which
refs were verified on the remote, which exist only locally, and old-to-new paths.

# Provenance: what was inspected and where this branch's content came from

Inventory taken on 2026-12-21, 06:50–07:05 UTC. The raw listings are in the consolidation workspace
(kept with the private handoff supplement, see [HANDOFF.md](../../HANDOFF.md)) and are summarised here.

## Scope inspected

**Remote refs verified on 2026-12-21 with `git ls-remote`.**
- `hs-chae/IEANTN_test`: 20 branches.
- `teorth/IEANTN`: 119 refs plus 420 pull refs.
- `hs-chae/goldbach_pv`: 7 branches.

**Every historical pin from the task exists as a commit.**

| Ref (IEANTN_test) | Pin | Remote head today |
|---|---|---|
| `research/ramanujan-source-first-pv-20261119` | `97c2f6bf` | `97c2f6bf` |
| `research/qrh-pv-synergy-20261114` | `30f672d9` (earlier audited snapshot `1710b5f9`) | `30f672d9` |
| `research/lcm-source-first-pv-20261112` | `9f108629` | `9f108629` |
| `research/rh-full-network-20261122` | `0e263885` | `0e263885` |
| `research/rh-frontier-prime-gaps-pnt-pv-20261128` | `a146837a` | `a146837a` |
| `qrh-2pv`, `qrh-2pv_B` | `ce12611`, `3280a3c` | `ce126117`, `3cdfef17` (`3280a3c` is its ancestor) |
| `exposure_test` | verify existence | `b5816f4e`; has `EXPOSURE_BASELINE_SOURCES.json` and the preparation tree |
| `agentB/pv-node-split-exp` | `a5f24d5`, `16cddb6` | never pushed; both commits recovered from the local clone `ieantn_qrh/IEANTN_test` |

**Local checkouts.**
- 281 checkouts of `IEANTN_test`, `teorth/IEANTN` and `goldbach_pv` on this machine. They form 105 repository/branch
  groups, many of them detached experiment copies in scratch directories.
- About 90 local-only branches. They were fetched read-only into an inventory mirror from the local repositories of Ivy
  (13 repositories), Jason (`ieantn_model_transfer`) and Agent B (`ieantn_qrh/IEANTN_test`).
- No original checkout was modified, and no dirty change was touched.

**Not accessible or not found.**
- Every listed repository was accessible.
- No separate PV repository or later fork of `IEANTN_test` was found beyond these.
- A missing ref does not establish that the work never existed. Only refs reachable from these repositories and local
  clones were inspected.

## Where this branch's content came from

| Path in this branch | Origin |
|---|---|
| `Solutions/LCMSourcePV.v1`, `Solutions/Lcm.v*` | `research/lcm-source-first-pv-20261112` and later RH branches |
| `Solutions/RamanujanSourcePV.v1`, `Solutions/RamanujanGap.v4`–`v6` | `research/ramanujan-source-first-pv-20261119` and RH branches |
| `Solutions/RH*`, `Solutions/PrimeInterval.v*`, `Solutions/PrimeQuantile.v*` and similar | `research/rh-*` branches, up to `rh-frontier-prime-gaps-pnt-pv-20261128` |
| `build-records/`, `scripts/build_record.py`, `computation`/`reason` metadata | `research/qrh-pv-synergy-20261114` @ `30f672d9` (Agent B, 2026-11-23) |
| `Solutions/MomentPNT.v1`, `Solutions/QRHPVSynergy.PUBLICATION` | `research/qrh-pv-synergy-20261114` |
| `scripts/native_assisted/`, `Solutions/ProgramVerification`, `QRHGlobalIntervals.v1`, `Table4Evolution.v1`, `RamanujanNumerics.v3` | ported from `qrh-2pv_B` in `a35c1ee8` |
| `Solutions/SourceVectorPNT.v1` | recovered from working files against `1710b5f9` (per `EXPOSURE_BASELINE_SOURCES.json`) |
| `Solutions/FKS2Numerics.v2` donor overlay (`fks2.c`, `sum.c`) | `hs-chae/goldbach_pv`, branch `hs-chae/fp` @ `3b3205d` |
| `docs/pv/`, `scripts/pv_quickstart.sh` | new in this branch |

**Not carried over from `qrh-2pv_B`.**
- `pv-evidence/` (native-assisted records);
- `pilots/` (`agentB-calibration`, `pv-replay`, `pv-twobackend`);
- `docs/program-verification/` (462 files);
- four tests (`test_pv_update.py`, `test_pv_metadata.py`, `test_page_proposals.py`, `test_native_assisted.py`).

The following shared paths differ in content from `qrh-2pv_B`: `IEANTN/Nodes` (28 files), `scripts/ieantn.py`, `README.md`,
`CLAUDE.md`, `docs/NODES.md`, `tests/test_ieantn.py`, and one file each in `Solutions/FKS2Numerics.v5`, `RamanujanNumerics.v2`
and `RamanujanGap.v3`.

**Not carried over from `exposure_test`.** Its 27 commits after `a35c1ee8` hold only the exposure-experiment
records: `EXPOSURE_BUILD_RECEIPTS/` (1,502 files), `EXPOSURE_INPUT_POLICY.json` and the baseline status and source
files at the root. No solution or node file changes after `a35c1ee8`.

## Fork and upstream

- **Fork base.** `teorth/IEANTN` `ef21db9b` (2026-10-30, PR #185).
- **Upstream since then.** `teorth/IEANTN` `main` (`c5279c56`, 2026-12-19) has 779 commits after the fork base, and
  62 solution directories the fork lacks.
- **Fork since then.** `a35c1ee8` has 121 commits after the fork base.
- **Merge status.** No upstream merge was attempted. The 49 receipts that fail `receipt provenance` are upstream
  receipts naming `teorth/IEANTN`.

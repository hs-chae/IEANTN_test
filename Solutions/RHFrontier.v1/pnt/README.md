# PNT, prime-power and zero-count frontier

This directory contains fourteen completed Lean mathematics components and a
separately managed, open source/claim audit. The public proof replay is
`reproduce_math.py`, with exact compiler/source/root pins in `MATH_SOURCES.json`.
The accepted fresh replay compiled82 application modules and checked all80 named
root dependencies against only `propext`, `Classical.choice` and `Quot.sound`.
It reused validated generic libraries, and **no application proof objects**.
This is ordinary kernel mathematics; it is not itself source-first C program PV.

| Component | Mathematical role and explicit boundary |
|---|---|
| `PrimePowerEnvelope` | Signed θ bounds from actual Mathlib prime-power decomposition and ψ bounds. |
| `EnvelopeComparison` | Exact box budget is smaller than Lee–Nosal Theorem1.2 for every real logarithmic height at least35. |
| `FinitePsiCells` | Generic real cell error from squared finite endpoint budgets. |
| `FinitePsiConsumer` | Integer/floor-cell transfer to every real point, including the0.804 coefficient. |
| `PrimePowerBaseCorrect` | Correctness of the actual source-model trial-division/prime-power routine and equality with Mathlib's Mangoldt/ψ sums. |
| `FinitePsiEndpointCells` | Endpoint-normalized real-cell transfer supporting0.8033 without losing the right-endpoint square-root gain. |
| `FinitePsiPrefixBounds` | The source-model floor-log prefix encloses the actual Chebyshev ψ sum, given the separately proved generic log error theorem. |
| `PopulationEarlier` | The unchanged strict-open prime-population family,1.03≤C≤16, starts at exp10 instead of exp24, from its original named Büthe inputs and old tail. |
| `PopulationDensity1423` | The fixed density-one coefficient2.14891875 applies from real x≥1423 under the same named inputs. |
| `LeeNosalPortfolio` | The box budget beats both latest Lee–Nosal Theorems1.1 and1.2 on every real log-height≥35, including the eventual change of which published branch is smaller. |
| `SignedPiEnvelope` | Actual J−π and square-prime correction give signed and interval π/Li₂ bounds with a strictly smaller upper envelope from logarithmic height70. Principal-value li offsets remain explicit and cancel only where proved. |
| `GMLatest` | Exact latest GMv5 rational-field specialization implies the oldv4 input, improves its primitive error by more than1.9851, and improves the same fixed-height ψ transport by more than3.9702/h. |
| `BellottiWongPortfolio` | Both Theorem1.1 branches and all four Corollary1.3 branches, with the correct7/8 center, produce signed all-height zero-count envelopes and a strict matched finite-band gain. |
| `SignedZeroStieltjes` | The actual multiplicity-counted finite Stieltjes identity consumes those envelopes for arbitrary continuously differentiable weights. The new budget is never larger than the matched Rosser budget and improves it by more than one quarter of the positive final weight when20≤log b≤25. |

Source predicates are hypotheses of the theorems, never new axioms. In particular,
the box provider is not asserted to follow from ordinary RH alone in this replay:
its original analytic interfaces remain explicit. Published Büthe computations,
GM, Rosser and Bellotti–Wong statements are not silently relabeled as independently
source-verified programs. The finite-ψ source-first C composition is maintained
in the sibling `pv` directory and is a separate acceptance boundary.

## Reproduce the mathematics

First obtain the campaign's pinned Lean/compiler and eight generic dependencies,
and run its public generic-context bootstrap/validation. Then execute, with an
owned memory/CPU guard appropriate to available host resources:

```sh
python3 reproduce_math.py --repository /absolute/repository \
  --context /absolute/validated-generic-context.json \
  --out /absolute/fresh-output
```

The output directory must be new. The script validates exact source/compiler
hashes, compiles the entire application closure afresh, audits the exact80 roots,
and records commands, source/object/log hashes, elapsed time, peak child RSS and
owned disk bytes in `RESULT.json`. External mathematical input arguments remain
visible in the theorem types. The completed replay took402seconds and about
6.64GiB peak compiler RSS on the recorded machine; resource limits are separate
from mathematical acceptance. The coordinator's retained guard receipt records
64GiB memory cap, four assigned CPUs, swap disabled and zero OOM events.

## Inventory and source/claim audit

The frozen broad census contains535 selected885fe868 rows and207 independently
live-checked upstream e25e4f8a rows, preserving742 written identities and606
contracts. Its original mechanical filter excluded node IDs containing the word
Ramanujan; that was not an exact semantic research exclusion. Reading the actual
contracts adds seven selected/five upstream inequality-only exclusions. The
separate exact scope ledger therefore retains528 selected/202 upstream written
rows (730 total,599 contracts). All29 initially omitted claims were inspected and
are dedicated inequality gaps/profiles/budgets; generic PNT/pi/Li theory remains
eligible even when a paper title or namespace mentions that historical work.
Original frozen censuses, packets and outcomes stay unchanged. Newly released
nodes have a separate current-release audit delta. None of these population
counts asserts completed source review; moved declarations retain both identities. A semantic
keyword match is triage only and never the inclusion rule. Generated node
annotations and full YAML/module/source-owned construction attribution must be
checked in addition to the exact primary formula, hypotheses, domain and constants.
The native source-audit support under `source_audit` is **nonexperimental** and
produces proposals requiring independent acceptance. An open ledger, a compiler
metadata receipt, or a successful model export does not establish source-audit
completion. See the coordinator's consolidated report for the final gate status.

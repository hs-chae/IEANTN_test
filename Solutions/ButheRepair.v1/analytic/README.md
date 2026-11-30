# Analytic reconstruction and packed prime moments

These modules repair selected uses of Büthe’s 2018 estimate. They do not assume
the refuted all-real 1.95 estimate starting at 1423. All domains below are real
intervals. The finite source-first provider and the campaign’s final composed
consumers live outside this directory; see the [campaign README](../README.md).

## Mathematical interfaces

| Module / selected theorem | Conclusion | Explicit numerical inputs |
| --- | --- | --- |
| `ButheAnalyticTransfer.finite_analytic_caps` | 0.18556√x ≤ x − θ(x) ≤ 1.905591√x on [10⁷, 5·10¹⁰] | Signed finite ψ band −0.8√x ≤ x − ψ(x) ≤ 0.81√x on [100, 5·10¹⁰]; global absolute ψ coefficient 0.94 |
| `ButheHighRange.highrange_caps` | 0.060825√x ≤ x − θ(x) ≤ 1.940785√x on [10⁷, 10¹⁹] | The preceding ψ inputs and Büthe Table 1 |
| `ButheTail196.theta_abs_196_without_table` | Absolute θ coefficient 1.96 on [10⁷, 10¹⁹] | Finite ψ band and global ψ coefficient 0.94; no Table 1 |
| `ButhePrimeLeft.prime_theta_left_eq_sub` | θ(q⁻) = θ(q) − log q for prime q | None |
| `ButheHighRange.full_prime_left` | q − θ(q⁻) < 2.1√q for primes 1000 < q < 10¹⁹ | Separate finite prime-left provider through 10⁷ and the high-range inputs |
| `ButheLeeBridge.finite_bridge` | Lee–Nosal’s absolute θ bound on [2657, 10¹⁹] | Four finite absolute θ caps through 12000; global ψ coefficient 0.94 only |
| `ButheAxlerBridge.axler_piecewise` | θ(x) > x − 0.15x/(log x)³ on [22,560,200,000, 10¹⁹] | Global ψ coefficient 0.94 and Table 1 |

The full Lean names use namespaces `ButheRepair.Analytic`, `ButheRepair.Lee`,
and `ButheRepair.Axler`, respectively. `ButheAnalyticAudit` checks the selected
12 roots, their required input edges, and the exclusion of the false θ node and
native execution axioms. Its accepted closure has only the usual standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

The Lee conclusion is

    |θ(x) − x| ≤ √x · log x · (log x − log(log x)) / (8π).

Its finite contracts use coefficients 1.79 on [2657,3000), 1.82 on [3000,3200),
1.90 on [3200,3400), and 1.95 on [3400,12000]. Above 12000 the proof obtains a
2.614 bound from the independent ψ input and proves the Lee coefficient is
large enough. This removes Table 1 and equation (6.2) from this selected bridge.
The bridge does not prove the RH tail of the full Lee–Nosal theorem.

The Axler conclusion proves the selected conditional analytic transfer from
22,560,200,000. The actual published proof (p. 6, equation (2.3)) already uses
its stronger estimate from 29,946,085,320, then checks primes in the lower window
[19,035,709,163, 29,946,085,320). Thus the new analytic threshold is 24.66394%
lower and the potential remaining lower window is 67.69597% shorter, with exact
reduction 7385885320/10910376157. These are interval-length comparisons, not
measured runtime or prime-check workload savings. The separate 1.95-based step
at 34,485,879,392 is a weaker comparison baseline. Our richer signed psi/Table 1
inputs remain explicit; this does not improve or reprove the complete published
Theorem 1 onset, its lower finite bridge, or its analytic tail.

## Exact packed numerical provider

`ButhePackedMoments` reuses the already proved segmented-prime-bit machinery and
adds a weighted-byte sum. For a block with first integer `lo` and length `count`,
`ButhePackedMomentMath.packedSummary_correct` proves that the executable Lean
expression equals

    number_of_primes · 100000000000000 + sum_of_those_primes.

Here the block is `lo ≤ n < lo + count`. The old generic infrastructure retains
its historical `RamanujanPV` namespace; no Ramanujan inequality is used or
investigated in this campaign.

`ButhePackedMomentDecode` proves unique quotient/remainder decoding and the
64-bit applicability bounds. Both the true and recorded moments must be less
than 10¹⁴. Preconditions include `count ≤ 1024` and `lo + count ≤ 10000001`;
the latter deliberately includes the final integer 10⁷.

The locked grid consists of 13,398 contiguous blocks `(a,b]` covering
`12000 < n ≤ 10000000`. Each Lean call uses `lo = a + 1` and `count = b − a`.
`packed-grid/` contains 105 batches of at most 128 exact equalities, proved with
`decide +kernel`. These facts are **kernel numerical verification**, not
source-first PV by themselves. The actual C source, source/AST correspondence,
execution model, correctness theorem, and mathematical consumer must also be
composed before a source-first PV claim is justified.

The generator reads the diagnostic grid but does not trust its counts or
moments: it emits theorem statements, and Lean must prove every equality.
`generate_packed_grid.py` requires fresh outputs and rejects noncanonical
numbers, gaps, impossible moments, and unexpected geometry.

## Reproduce this directory

Use the pinned compiler and generic library context from the campaign
reproduction setup. `context.json` must specify the compiler path and SHA-256,
`generic_lean_path`, and the pinned generic dependency identities. Application
objects are rebuilt; the runner does not search historical application caches.
The paths below are placeholders to be set to fresh, experiment-owned paths.

```sh
python3 Solutions/ButheRepair.v1/analytic/reproduce_analytic.py \
  --repository "$REPOSITORY" --context "$CONTEXT" \
  --workspace "$FRESH_ANALYTIC_WORKSPACE" --module ButheAnalyticAudit
```

This compiles the full selected analytic source closure and records source,
object, compiler, command, timing, and log hashes. Never reuse an output path
from an earlier run.

Regenerate the exact grid statements from the retained locked CSV:

```sh
python3 Solutions/ButheRepair.v1/analytic/generate_packed_grid.py \
  --grid "$LOCKED_BLOCKS_CSV" --output "$FRESH_GENERATED_DIRECTORY" \
  --manifest "$FRESH_GENERATED_MANIFEST"
```

The fixed CSV SHA-256 is
`0ab5f60c28d1f26e1fe176157afc550dff317f32d30520e96f35d1f1f7b66618`.
The original selected grid and generated module source hashes are retained in
the campaign evidence manifest. Each generated module can be rebuilt using the
same runner with `--module ButhePackedGrid000`, etc., after locating the generated
sources under this directory. Include `--module ButhePackedMomentDecode` to
rebuild the mathematical decoding wrapper. A complete run must compile all
105 modules, not only the first and last examples. For a single complete numerical closure and all-root audit, use:

```sh
python3 Solutions/ButheRepair.v1/analytic/reproduce_analytic.py \
  --repository "$REPOSITORY" --context "$CONTEXT" \
  --workspace "$FRESH_FULL_GRID_WORKSPACE" --module ButhePackedGridAudit
```

This root imports all 105 numerical batches and the decoding wrapper, checks
all 13,398 theorem types and standard-axiom sets, and confirms contiguous
coverage through the integer 10⁷. It remains kernel-only until composed with
the actual verified C source and final ANT consumer. Add the separate root
`--module ButheTail196` to rebuild the table-free analytic transfer. Parallel
runs must use separate workspaces and matched source/library pins.

The actual generation CLI was checked under normal Python, `-O`, and `-OO`:
all three regenerate byte-identical module sources and reject malformed inputs
and reused output directories. No acceptance condition depends on `assert`.
These CLI tests do not replace Lean compilation.

## Boolean primality model

`ButheBooleanPrimeMath` defines the fuel-indexed boolean trial-division model
used by the replacement C moment program. `primeLoop_correct` proves the loop
returns the primality indicator when `n ≥ 2`, `p ≥ 2`, `p ≤ n.minFac`, and
`n + 1 ≤ fuel + p`. `isPrimeValue_correct` proves the top-level classifier is
the prime indicator for every natural number, including 0 and 1. The proof
uses Mathlib’s least-prime-factor lemmas and introduces no execution assumption.

This is pure arithmetic correctness; the actual C while-loop refinement and
source correspondence are separate modules in the source-first path. Rebuild
it with `--module ButheBooleanPrimeMath`. The final reproduction runner was
actually exercised from fresh application-object directories under normal
Python, `-O`, and `-OO`, rebuilding this model and the table-free analytic
transfer each time. All three runs produced byte-identical compiled objects
and standard-axiom closures. Empty requested builds and invalid options were
also rejected in all three modes.

## Source and trust boundaries

Büthe’s published §6.1 derives its θ estimate analytically above 10⁷ and assigns
the smaller range to direct computation. Lemma 1 applies on [a²,b]; the first
ψ data band used here is equation (6.2), not Table 1. The later bands use Table 1.
The original paper separately records a 10⁻¹⁰ approximation target, 0.016 roundoff
allowance, and extrema checks below 6·10⁻¹². The counterexample does not establish
that neglected rounding caused the error.

The original 97-page thesis, its 127-page data appendix, and 35 ancillary files
were recovered from the national-library archive at
<https://d-nb.info/1080561056/34>. They include `psi-bounds6` and `psb-check` logs
through 10¹⁹. They establish recoverable original numerical outputs and error
budgets; the archive does not supply those programs’ C sources or the required
zero ordinates. Full source-first verification of the original high-range
ψ/Table 1 computations remains a separate, explicitly open root. A theorem
with these literature-backed hypotheses is not a completed verification of
those computations.

The numerical provider in this directory trusts Lean’s kernel and the documented
ordinary software/hardware infrastructure. The composed source-first path also
uses the campaign’s specified C semantics and accepted compiler/runtime/OS/
hardware contracts. Syntactic source correspondence does not establish that the
chosen C execution model covers every possible feature of the complete C
language; only the exercised supported fragment is claimed.

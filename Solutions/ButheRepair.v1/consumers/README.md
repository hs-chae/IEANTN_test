# Source-linked consumer repairs

This directory separates source-verified C numerical states from the additional
Lean kernel arithmetic that uses them. The weighted Fan certificate is not a
separate source-verified weighted C program. The numerical C source, independent
source-correspondence relation, execution semantics, correctness, and retained
prefix states belong to the `../pv/` provider.

The compiler, Lean core runtime, operating system and hardware are trusted as
specified by the campaign. Formal intermediate C states are modeled trace states;
the physical C executable prints an exit/status result, not every intermediate
word. Hashes and execution receipts associate the actual source and physical runs.

## Completed selected consumers

* `LichtmanPomeranceActual.lean`: the actual C states at 2000 and 2100 prove
  0.05084 ≤ Σ(2000<p≤2100) log(p)/p ≤0.05340, and
  2.38 ≤ Σ(2000<p≤2100) log(p)/(√p−1) ≤2.45. The source Lemma4.1 and
  Section4.1 integral formulas are formally identified before comparing interval
  widths (>94% and >96% reduction for these selected finite blocks). This does
  not reproduce the paper's giant smooth-number computations or prove a new
  full smooth-number theorem.
* `FanFiniteActual.lean`: all 116 primes241≤q<1000 and all 67,951 strict admissible
  prime pairs q<r,r³≤q⁴ satisfy the actual weighted-prime epsilon factor bound.
  A separate diagonal proof covers r=q. The real endpoint r≤q^(4/3) is proved
  equivalent to the exact integer condition, rather than approximated numerically.
  The final strict comparison is0.57163·(1+ε(q,r)log(q))⁵<0.6.
* `FanPrimeCountCoverage.lean`: the source program's retained prime count1229
  proves completeness of the finite prime list by subset and equal cardinality.
  It does not enumerate all composites a second time. List coverage is a
  permutation statement; it does not identify an ordered list with the arbitrary
  representative chosen by the noncomputable `Finset.toList`.
* `FanAbelTransfer.lean`: actual inclusive weighted-prime partial summation gives
  ε(q,r)≤(q−θ(q−))/(q·log(q)²), under the explicit θ(t)≤t input on[q,r]. A
  repaired2.1√q prime-left envelope then suffices for the strict coefficient.
* `FanScaledAbelTransfer.lean`: the original r>10¹⁹ branch follows from the
  explicit existing literature hypothesis BKLNW Corollary11.2:
  |θ(x)−x|<3.965x/log(x)² for every real x≥2. This published input is not
  asserted as a new theorem or axiom. Its original locator is arXiv2002.11068v2,
  PDF page16, formula(3.39), table(k=2,M=3.965,X₀=2), also cited in
  Fan–Pomerance JNT254(2024),page183. For q≥10¹⁴ the proof usesδ=1/250 and
  ε(q,r)log(q)≤δ+2δ/log(q)+1/q<1/103. This is a validity argument with slack.
* `FanBuchstabTransfer.lean`: defines the actual positive integers with no small
  prime factor, proves their least-prime-factor product/quotient bijection, and
  proves the finite Buchstab decomposition, including the integer1. The source's
  prime-left equation(20) and count inequality(21) follow for actual counts from
  the original coefficient bounds applied to the base and child counts. There
  is no assumed abstract coefficient recurrence in these counting proofs.

* `FanAllRange.lean`: all primes q ≥ 241, q ≤ r and r³ ≤ q⁴ satisfy both
  ε(q,r)log(q) ≤ 1/103 and the strict equation (23) comparison. The hypotheses
  are precisely the original finite ψ band, global ψ theorem and BKLNW3.965
  θ band. The original Table1 θ statement is not a hypothesis.
* `FanPhiReal.lean` and `FanPhiIteration.lean`: one-sided cutoff continuity,
  actual real Buchstab counting and the uniform factor budget prove
  c(k+1) = (104/103)c(k) for actual Φ bounds, then all five stages through8.
  Consequently Φ(x,y) < 0.6x/log(y) for every real y ≥ 241 and y² ≤ x,
  conditional on the unchanged original Section5 base and Section4 large-u
  bounds and the three explicitly named numerical literature inputs.

The real iteration-domain bookkeeping is proved. The original Section5 base
bound (strict0.57163 for y ≥ 241,y² ≤ x < y³) and Section4 large-u theorem
(strict0.6 for y ≥ 241,u ≥ 7.5) remain explicit literature hypotheses. Their
combinatorial/numerical derivations are not newly formalized or source-first
reverified here. The separate small-y part of the paper is outside this selected
repair. Thus this is a completed conditional repair of the y ≥ 241 proof, not
an unconditional formalization of the entire paper. The printed equation (22)
reverses its range; our iteration proves its domain rather than assuming that
printed range.

## Reproduce from a clean environment

1. Install the pinned Lean and mathlib versions specified in the parent campaign
   README and its context receipt. Rebuild the prerequisite C source provider and
   the prime-left analytic interface using that campaign's reproduction pipeline.
   Preserve their fresh source/object hashes and receipts. A cached historical
   object without a validated source receipt is not a prerequisite verification.
2. Create a JSON list of prerequisite entries, each with`receipt`,`sha256`, and
   `objects`. Receipt source paths and object hashes must refer to this clean run.
   The consumer runner validates every entry; it does not silently assume these
   prerequisites or rebuild the C executable itself.
3. Regenerate the numerical proof inputs:

   ```sh
   /usr/bin/python3 Solutions/ButheRepair.v1/reproduction/generate_fan_finite_inputs.py \
     --repository REPO --out FRESH_NUMERICAL_DIRECTORY
   ```

   This recomputes the prime/logarithm/reciprocal/prefix records and reconstructs
   all 42 fixed numerical Lean source files. Every file must match the accepted
   source hash in`generated/SOURCE_MANIFEST.json`. The Python producer is
   untrusted; this hash roundtrip alone is not mathematical verification.
4. Under the campaign's resource/sandbox supervisor, execute the consumer stage:

   ```sh
   /usr/bin/python3 Solutions/ButheRepair.v1/reproduction/reproduce_consumer_stage.py \
     --repository REPO --context PINNED_CONTEXT.json \
     --prefixes FRESH_PREREQUISITES.json --out FRESH_BUILD_DIRECTORY
   ```

   This regenerates inputs again, freshly compiles all 57 selected modules plus
   the final audit, and requires all 56 exact proof-root identities with only
   Lean's standard axioms. It preserves per-module commands, source/object hashes,
   time/RSS reports and diagnostics. Repeat with`python3 -O` and`python3 -OO`
   in separate fresh output directories. Validation uses explicit checks, never
   Python assertions or`__debug__`.
5. Retain source code, parameter/version manifests, receipts, hashes and accepted
   proof artifacts. Generated duplicate data, development caches and stopped-run
   scratch may be removed only after regeneration and replay are actually checked.

The fixed numerical data use scale 10⁹, log-word error width 896,1229 prime rows,
32 rows per proof chunk and no randomness. The earlier monolithic and three-worker
OOM runs remain historical failures. Efficient kernel primality certificates in
later chunks change proof evaluation cost without changing the numerical C
program, mathematical table, selected pairs, hypotheses or conclusion.

The57-module manifest and56-root audit preserve the original core replay scope.
The later all-range, actual-real-Phi and network adapters are additional modules;
the parent campaign's full source-cold graph rebuild covers those extensions.
Do not interpret the core stage receipt as a replay of files absent from its
explicit manifest. Exact declarations and hypotheses are available directly in
the Lean source and in the campaign's final closure audit.

For the frozen 503-module application import closure and a freshly rebuilt C
provider, use the public runner below. Its explicit v2 source map predates the
final exact-budget, psi-only and canonical append; it must not be reported as
a replay of those absent additions:

```sh
/usr/bin/python3 Solutions/ButheRepair.v1/reproduction/reproduce_all.py \
  --repository REPO --context PINNED_CONTEXT.json \
  --manifest REPO/Solutions/ButheRepair.v1/reproduction/APPLICATION_SOURCE_MAP_v2.json \
  --out FRESH_FULL_BUILD_DIRECTORY --jobs 4
```

Run it under the campaign resource/sandbox supervisor. It regenerates numerical
inputs, executes the physical C replay and compiles the application sources; it
accepts no old application object directory. A later source-map version may append
final network roots through its explicit same-run resume mechanism. The complete
full-run status belongs to its final receipt, independently of the already
completed modular consumer receipts described above.


## Additive exact-budget and psi-only results

`FanExactBudget.lean` records the exact five-stage coefficient
`21733603081216 / 36227314821875`, proves it is less than `0.599924`, and
bounds the actual real rough count on `y >= 241`, `y^2 <= x < y^8`.
This limited-range result does not require the original large-u input.
It does require the original base input. A uniform coefficient below 0.6
for all u is not asserted.

`FanPhiIterationBudget.lean` proves the unchanged actual Buchstab/counting
argument with a precisely defined pairwise epsilon budget as an explicit
parameter. `FanPsiOnly.lean` discharges that parameter with the actual finite
source-linked provider and the proved `PsiOnlyTheta` analytic transfer. It
then proves all-range equation (23), the full actual real Phi conclusion,
and the exact limited-u bound. This variant needs only the original global
psi band and the BKLNW input as numerical literature premises. The original
base and large-u counting inputs remain required where their domains are used.
The finite eq. (6.2) premise and Table 1 are absent from its proof closure.
The earlier three-input files and conclusions are preserved.

`FanPsiOnlyAudit.lean` recursively checks both theorem types and proof values,
rejecting eq. (6.2), `FinitePsiBand`, Table 1, the false all-real theta premise,
nonstandard native execution axioms and `sorryAx`. It also checks that the
actual finite epsilon provider, psi-only prime-left/theta transfers and actual
real counting proof occur in the final dependency closure. This is separate
from verification of the generic compiler/runtime/OS/hardware contracts, which
remain trusted. Weighted integer certificate calculations remain Lean kernel
postprocessing of source-verified C words; no new weighted C program is claimed.

The core bridge `IEANTN/Bridges/ButheRepair/ToIntegerInput.lean` separately
recovers the existing integer-only 1.95 interface from the repaired global
bound and optimum bracket, including the four small integers 1423 through1426.
It does not import the false original all-real premise.

A complete final replay must use the final source-map version containing these
additions and the canonical adapters. The frozen v2/503-module receipt alone
is not that final acceptance; the parent campaign records the source-only
same-run append and its independently checked final receipt.


`integration/FanPsiOnlyCanonical.lean` exposes the exact node-inline epsilon
budget, a generic actual-counting consumer of that budget, and the closed
four-original-root application. `integration/IntegerActual.lean` applies the
actual global repaired provider to the old integer interface.
`integration/FinalAdaptersAudit.lean` requires those producer/consumer edges
and excludes the false all-real theta premise and native execution axioms;
its Fan-only audit additionally excludes eq. (6.2) and Table 1.

# RH frontier numerical programs

This directory preserves separate numerical programs and proof states. A C run,
a kernel-only numerical proof, and source-first program verification are different
results. Historical candidate sources are retained; an uncompiled Lean file is
not an accepted proof.

## Completed source-first moment provider

`fap_signed_moments.c` preserves the original 400 Fap nodes, mesh 80, and exact
1e16 coefficient encoding. It computes directed affine polynomial moments using
1e8 node rounding and 1e6 weight rounding. Its actual three decimal outputs are:

```
24097054823626
12606933720564
10967102019662
```

At scale 1e14 these enclose the signed second moment from above, the signed fourth
moment from below, and the sixth absolute moment from above. The resulting caps
are respectively 241/1000, 1/8, and 3/25. They are consumed by the new analytic
signed-log refinement; the original FFT norm and analytic assumptions are separate.

The completed chain is `FapMomentSource.actual_source_syntax` → the checked uint64
statement interpreter in `FapMomentExecution` → the three `actual_*` execution
lemmas → the real C printf harness in `FapMomentSourceFinal.actual_source_main_result`
→ `source_output_qspec` → `source_first_rational_caps`. The original rational
input is identified in `FapMomentRational`; its integral interpretation is proved
in `../gaps/AffineEvenMoments.lean`. The source-output theorem quantifies over the
actual returned words and consumes them in the mathematical enclosures.

`FapMomentTrustAudit` checks ten theorem roots, seven direct proof dependencies,
all three C execution leaves, source syntax, and source-output consumption.
`FapMomentControl` proves exactly the same moment caps with kernel-only rational
computation. This is a control for the new moment layer; it does not remove the
other FFT or scalar programs from a downstream ANT theorem. There is no claimed
mathematical advantage caused by source verification.

## Finite psi program

`finite_psi.c` preserves the earlier 0.804 scan on integer cells 101 through
10000. `finite_psi_endpoints.c` separately checks 0.8033 on all 11900 cells
101 through 12000. It uses trial division for prime powers, a 14-term directed
fixed-point logarithm, and two endpoint-normalized error budgets. Guards precede
every potentially large budget square. Actual O0, O2, O3 and UBSan executions
return zero. A false coefficient provides a separate negative control.

`FinitePsiModel`, `FinitePsiArithmetic`, `FinitePsiCheckModel`, `FinitePsiCheckSound`,
`FinitePsiCheckedCells`, and `FinitePsiBudgets` provide the exact arithmetic
projection and the exhaustive kernel-checked endpoint inequalities. The prime-
power interpretation and passage to every real point of every cell are in
`../pnt`. `../integration/FiniteLogBounds.lean` proves the numerical logarithm's
error for every input 2 through 16383. Source syntax and checked execution
semantics are in `FinitePsiEndpointSource` and `FinitePsiEndpointExecution`.

The complete closed C execution proof finished in 1938.72 seconds with a measured
peak compiler RSS of 200205392 KiB (190.931 GiB), without swap or OOM. The actual
source-first theorem is `FinitePsiSourceFinal.source_first_psi_08033`; it proves
the error bound at every real point from 101 through 12000. The explicit
fixed-input refinement consumes the actual C main's successful status, then
recovers all streamed arithmetic budgets and the mathematical consumer. It does
not assert a generic source-refinement theorem for arbitrary grid sizes.
`FinitePsiTrustAudit` checks nine typed roots, seven direct dependencies, source-
output premise use, all numerical/analytic components and the matched control's
exclusion of source execution. All selected theorem closures use only Lean's
standard foundational axioms. `FinitePsiKernelControl` proves the same exact
mathematical result without the source-provenance layer.

`reproduce_psi.py` and `PSI_SOURCE_MANIFEST.json` specify the complete 28-module
source-cold pipeline. It regenerates and compares the candidate front end,
executes all four actual C builds and compiles the complete source/math/control
closure using only pinned generic libraries. A new combined replay is separate
from the completed source-associated component proofs; its final receipt must
be checked before claiming that replay finished. Run it under the existing
owned 300 GiB, no-swap supervisor described in the reproduction guide:

```sh
python3 -B Solutions/RHFrontier.v1/pv/reproduce_psi.py \
  --context /fresh/generic-context.json --out /fresh/psi-source-cold
```

`FinitePsiSourceMutations` is explicitly an ordinary native-assisted regression
test module and is absent from every final theorem import. It rejects five
source mutations and accepts a supported comment. A separately preserved test
attempt using kernel normalization of `String.replace` was intentionally
stopped after exceeding its estimated memory footprint; it was not an OOM or a
mathematical failure. All subsequent compiler attempts use bounded supervisors.

## New population profile: completed source-first application proof

The exact new input is `../gaps/PopulationAffineData.lean`, with 400 nodes, mesh80
and the original encoding convention. `generate_population.py` deterministically
instantiates the original recursive N17 FFT. The first actual instantiation
returned the genuine error sentinel: the old two-limb output converter could not
represent a 1.6813 bound at scale1e18. The separately retained guarded three-limb
revision computes 1681334247971481075.

The old 20ulp real-error budget cannot be reused merely because the grid is
unchanged: the new coefficient mass is larger. The separately versioned
`population_fft_recursive_v3.c` uses 100ulp and computes
1681334247971481155. All four actual compiler modes agree. Physical agreement
is separate from the completed real-norm and source-first proofs described below;
those proofs additionally connect the actual source and full modeled execution.

`produce_population_fft.py` proposes a complete new exact integer FFT trace;
`reproduce_population_fft.py` kernel-checks every stage, twiddle relation,
absolute sum and quadrature accumulator in fresh application objects. These
are mathematical certificates, not source-first PV by themselves. Their
integer source numerator with 20ulp is retained as an integer computation;
the new real norm requires the separately justified 100ulp allowance.
The coefficient multiplier in the mathematical FFT input is 1e20: the source
stores its apparent factor100 starting at base1e9 limb2.

The complete changed-input source-first chain is now kernel checked:
`PopulationInputSource` proves the actual typed input lookup for every valid
index; `PopulationConvert3Source` proves the guarded three-limb call, all failure
branches, caller storage and lifetime effects; `PopulationFFTFullTransport`
checks 246 fresh declarations connecting the new source to allocation,
initialization, recursive execution, rounding, main and universal output
classification. `PopulationFFTCertificate` supplies the freshly verified full
N17 trace and proves its input is exactly the source loader's input.

`PopulationSourceFinal` identifies the actual source word
1681334247971481155 and proves its real periodic integral enclosure, then the
Fourier norm cap 1.681335. `PopulationSourceConsumers` consumes that source-linked
norm in the population line 0.9438 + 1.1199 alpha and the updated best-of-curves
envelope, with every pre-existing analytic premise explicit and unchanged.
`PopulationTrustAudit` checks thirteen roots, nine direct proof dependencies,
source-output consumption, standard axioms only and the matched kernel control.
`PopulationStandaloneConsumer` and `PopulationStandaloneAudit` prove the identical
line with the same analytic assumptions without importing the old envelope.
The complete associated builds have passed; separate whole-cone source-cold
replays remain a distinct reproducibility obligation. The full updated-envelope
replay includes its old W4 N24 providers, while the standalone replay excludes
that old envelope. Neither may be reported as completion of the other.

`CheckedReinstantiation` is an untrusted proof-term proposer, with explicit
synchronous kernel checks before registration. Tests confirm both dependent-
record transport and actual kernel rejection of an invalid replacement. It
does not assume that a replacement is correct and introduces no numerical
execution axiom. A separately versioned `w4_fft_convert3_recursive.c` preserves
the old W4 input and algorithm while sharing the three-limb converter, so both
cases of the reused generic profile API can satisfy the new conversion contract.
The original W4 source and results remain unchanged.

The new integer FFT can be regenerated and verified from a clean environment:

```sh
python3 -B Solutions/RHFrontier.v1/pv/generate_population_v3.py --out /fresh/input
python3 -B Solutions/RHFrontier.v1/pv/produce_population_fft.py \
  --stages 17 --witness /fresh/input/witness.json --out /fresh/candidate
python3 -B Solutions/RHFrontier.v1/pv/reproduce_population_fft.py \
  --context /fresh/generic-context.json --candidate /fresh/candidate \
  --run /fresh/integer-replay --workers 3
python3 -B Solutions/RHFrontier.v1/pv/verify_population_fft.py \
  --run /fresh/integer-replay --out /fresh/integer-review.json
```

Use an appropriately admitted owned memory supervisor for the compiler command;
the measured complete trace used a 64 GiB cap. The strict independent review
checks all 43 application modules, exact objects and compiler records, and all
36 printed axiom audits. Its actual CLI passes in normal Python, `-O` and `-OO`.
This integer-only trace pipeline is kernel certificate verification. It is a
component of the complete source-first chain above, not by itself source-first PV.
The independent strict reviewer also rejected malformed duplicate-key and NaN
JSON on all four active routes under normal Python, `-O` and `-OO` (24 tests).
`PopulationSourceMutations` is an optional native-assisted regression module;
its five mutated sources are rejected and a supported trailing comment accepted.
It is excluded from all final mathematical imports and introduces no theorem.
`test_convert3.py` additionally checks 20012 boundary/random cases under each of
O0/O2/O3 using seed 20261128; those physical regressions are separate from the
universal Lean source-call theorem.

## Complete standalone source-cold replay

The standalone manifest fixes all 723 application/source modules, including both
original and new N17 numerical traces. Its 68 CSV files (206911289 bytes) are
regenerated in separate directories: the two inputs deliberately use different
layer data with the same historical basenames. All proof objects are rebuilt
from scratch; only the pinned compiler and eight generic libraries are reused.
The exact manifest SHA256 is
`e0e8d787a52944f02c810717610de5048d6708bbda8e6badb38900ca7b9d7d6b`.

Inside an admitted owned physical-memory/no-swap supervisor, from the repository
root, use a fresh output directory:

```sh
python3 -B Solutions/RHFrontier.v1/pv/reproduce_population_source.py \
  --context /fresh/generic-context.json \
  --manifest Solutions/RHFrontier.v1/pv/POPULATION_STANDALONE_SOURCE_MANIFEST.json \
  --manifest-sha256 e0e8d787a52944f02c810717610de5048d6708bbda8e6badb38900ca7b9d7d6b \
  --out /fresh/population-source-cold --workers 3 --physical
```

The script regenerates and compares both actual C front ends, regenerates all
numerical data, optionally executes the four actual new-C builds, compiles the
complete selected source/proof cone and checks the final thirteen-root,
seven-edge trust audit. `--preflight-only` checks the pinned sources/import
inventory without accepting a mathematical proof. Omit `--physical` only when
separately preserved unchanged physical-execution evidence is intentionally
being reused; the receipt explicitly records that choice. The standalone replay
is distinct from the full updated-envelope replay and its old W4 N24 providers.
A running replay is incomplete until its final result and resource receipts pass.
Cgroup peak memory is recorded when the host exposes that optional counter;
otherwise individual compiler RSS and the supervisor's sampled measurements
remain available and must not be described as an exact cgroup peak.

## Full updated-envelope source-cold replay

The separate full manifest fixes 1815 modules and 1005 CSV files totalling
15151037775 bytes. It includes the original W4 N24 providers and the current
vendored LeanCert sources, which are recompiled rather than treated as an extra
generic dependency. The original N24 producer uses stages24, chunk-log13 and
pairs-per-module524288; its existing compact source-only transformer changes
only the two already specified proof bodies while preserving mathematical
statements, numerical algorithms, inputs and parameters. Every regenerated
source and CSV must match the exact manifest before any proof is accepted.

```sh
python3 -B Solutions/RHFrontier.v1/pv/reproduce_population_source.py \
  --context /fresh/generic-context.json \
  --manifest Solutions/RHFrontier.v1/pv/POPULATION_UPDATED_ENVELOPE_SOURCE_MANIFEST.json \
  --manifest-sha256 9a02b12503f86f71ab550cacdf17f0ffdfee39832c5c94dda4b58b004b52499f \
  --out /fresh/full-population-source-cold --workers 2 --physical
```

Use a separately owned workspace and an admitted memory/storage allowance;
sharing a workspace measured by another run's smaller disk guard can stop that
other run. The present full replay uses an owned300GiB no-swap limit,160GiB
scratch limit and six-hour deadline, with a separate shared288GiB study disk
guard and256GiB host reserve. Its actual fresh RAM and disk admission are
recorded independently. The standalone and full replay receipts have different
scopes; completion of either one never substitutes for completion of the other.

## Reproduce physical executions and source correspondence

From the repository root, use a fresh output directory:

```sh
python3 -B Solutions/RHFrontier.v1/pv/reproduce_c.py \
  --source Solutions/RHFrontier.v1/pv/finite_psi_endpoints.c \
  --out /fresh/psi-physical --expected 0
python3 -B Solutions/RHFrontier.v1/pv/generate_frontend.py \
  --source Solutions/RHFrontier.v1/pv/finite_psi_endpoints.c \
  --stem FinitePsiEndpoint --namespace RHFrontier.FinitePsiEndpointPV \
  --out /fresh/psi-front-end
```

The first command records compiler version/hash, exact flags, binary/source/output
hashes, elapsed time and GNU resource measurements for all four compiler modes.
The second regenerates untrusted candidate AST/source modules. They require Lean
compilation; generation is not acceptance. Use `generate_array_frontend.py` for
the pointer/array FFT fragment. Every acceptance check uses explicit exceptions,
not Python assertions. Production numerical programs are deterministic; the
optional converter regression records its explicit seed 20261128.

Use the existing pinned generic context and source-cold reproduction workflow
in `../../RH080Next.v1/reproduction/README.md` for Lean. Rebuild application
proofs from current pinned source; do not reuse an old Fap numerical object as a
new profile's proof. Exact current proof and resource receipts must accompany a
claimed completion.

## Trust boundary

The scalar execution model rejects unsigned overflow, unsigned underflow and
zero divisors. Successful checked AST execution therefore certifies those
application arithmetic conditions. The independently specified source syntax
relation includes supported expression grouping/precedence and preprocessing;
it is stronger than an isolated token-list equality.

The model is a specified C fragment. Its adequacy for the pinned C compiler and
ABI is disclosed rather than proved as the complete ISO C implementation.
Compiler/core runtime, operating-system and libc I/O contracts, and hardware
remain trusted when associating physical executions with the model. Generic
memory API contracts for the FFT must additionally permit real allocation
failure and correct lifetimes, without assuming initialized application state
or a correct numerical answer. No new numerical execution axiom is introduced.

## Clean-environment reproduction

Use [REPRODUCING_SOURCE_FIRST.md](REPRODUCING_SOURCE_FIRST.md) and the additive
`reproduce_source_first.py` entry point. It accepts the checkout, a fresh output
path and a pinned generic context, and dispatches exact preflight, actual C or
complete source-cold proof pipelines. Its fixed manifests include all27moment,
28psi,723standalone-population and1815full-envelope application modules. The
current campaign’s later canonical/mathematical delta is a separate replay;
standalone success does not replace the full updated envelope.

## Current reproduction entry point

`reproduce_source_first.py` now selects the explicitly bound corrected population
manifests:723modules for the standalone line and1824for the complete updated
envelope. See [the corrected reproduction instructions](REPRODUCING_POPULATION_BINDINGS.md).
The original full1815-module inventory failed because a flat module name selected
the new FFT final in place of an inherited scalar final; its failed runs and
manifest remain historical evidence, not complete verification. The original
standalone723-source result remains accepted at its original pins.

`reproduce_source_first_v1_historical.py` preserves the previous dispatch exactly.
The versioned clean population driver rebuilds sources/data from scratch; the
versioned resume driver only reuses validated successful objects from this study
and reports modular source-cold acceptance separately.

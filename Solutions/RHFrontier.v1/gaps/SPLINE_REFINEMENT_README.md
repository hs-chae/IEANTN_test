# Independently checked B8 refinement experiment

This is an external computational mathematics experiment. It does not install
a new uniform prime-gap theorem, a Lean numerical fact, or a source-first PV
provider. All original candidates and historical outcomes are preserved.

The old 4096-grid proposal appeared to give 0.851047999, but independent
continuum checking rejected it at 0.851052897653. The denser 16384-grid
proposal also remained worse than the pinned Malko witness: its true ratio
was 0.8510513099474364. Neither is promoted into the network.

The new program integrates the continuous sign regions of the Fourier
polynomial and spline wings using native numerical roots, builds supporting
objective cuts, runs 600 LP steps and an additional BFGS local search, and
rounds the resulting coefficients at scale 10^12. Every search operation is
unverified. The LP stopped at its iteration limit and BFGS reported precision
loss; neither outcome is an optimality certificate.

An independent program isolates all real roots using exact rational Sympy
polynomials, integrates the signed regions with 320-bit Arb enclosures, and
checks both the original and changed data. It encloses the original ratio at
0.8510511243841924364014164 and the new ratio at
0.8510511243764986849340436. Its exact positive gain lower bound is
1923437866843 / 250000000000000000000000, about 7.69e-12.
This tiny functional-ratio improvement has not supplied a source-verified
spline norm/class/finite explicit budget or a full ANT consumer. It is not a
best-known-result or whole-ray-bound claim.

## Reproduce from the preserved small inputs

Use Python3.12.9 and numpy2.5.5, scipy1.18.1, sympy1.14.0 and
python-flint0.9.0. The exact original Malko PrimeGaps.lean and the 48-coefficient
seed CANDIDATE.json are preserved locked small inputs and must accompany any
reproduction bundle. Their
hashes, source locators and all parameters are recorded in the run receipts.
They do not require retaining any large prime lists or numerical arrays.

Run from a clean output directory:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B reproduce_spline_refinement.py \
      --source PINNED_MALKO_PrimeGaps.lean --seed PINNED_SEED_CANDIDATE.json --out FRESH

The script regenerates the proposed numerical data, independently certifies
both witnesses, explicitly rejects a nonpositive enclosure gap, and records
exact source/input/artifact hashes, commands, versions, wall time and GNU-time
peak individual-process RSS. It does not use Python assert for acceptance.
No random sampling seed is used. A real complete rerun is recorded at
spline-refinement-reproduction-v1/RESULT.json: all three child commands exited
zero, and the exact enclosure was reproduced. Search wall time was54.15s with
104072KiB maximum RSS; new certification was4.24s with72340KiB maximum RSS.
The search and certificate stages used64GiB application caps; no OOM
kill was reported; kernel OOM-event counters were not retained for these short
external scouts. Numeric matrices/root scratch lived in memory and were released;
only minimal coefficients, histories, sources and receipts are retained.

The external checking trust includes Python, Sympy exact root isolation,
Arb/FLINT, their runtime and hardware. This has not been formalized in Lean or
connected through source-first C program verification. The separate accepted
Lean Fap181/182 and population results use their own existing source-verified
providers; this experiment adds no premise to those theorem closures.

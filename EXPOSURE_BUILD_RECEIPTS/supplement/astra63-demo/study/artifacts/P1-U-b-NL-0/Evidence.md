# Scope and reproducibility

Only analytic input used: the problem's granted strict two-sided bracket
for real x >= exp(3400), coefficients -166 and 406 with scale
x/(log x)^6. Its stated provenance is Fiori, Kadiri and Swidinsky,
arXiv:2206.12557v2 (3); neither that derivation nor any additional
paper result is needed or independently certified here. No finite
prime computation or zero information is used.

Proof.md gives the argument. Contributions here are the positive
coefficient identity after shifting to the smaller log, the asymmetric
one-point transfer test, budget comparisons and envelope optimality,
actual-prime obstruction examples and the exponent-five transition.

Run in the supplied environment (Lean 4.34.0-rc2, supplied Mathlib):

    cd /work
    LEAN_PATH=/work:$LEAN_PATH lean -j2 Robust.lean
    /usr/bin/python3 floors.py

Both succeeded. Robust.lean imports Mathlib. Robust.identity proves
the rational identity by field clearing and ring normalization;
propagate compares the reciprocal polynomials; pair proves the
two-value estimate. Robust.transfer takes an arbitrary real center P,
its Bracket hypothesis, nonnegativity on the range and separate
one-sided budgets. Robust.benchmark proves the 550 result with strict
bound 266182/1000000 from Bracket and the absolute error and sign
hypotheses. Instantiate P on positive reals with prime counting and
extend f and P arbitrarily elsewhere. Robust.checks proves the four
additional threshold comparisons. For benchmark, transfer and checks
the printed dependencies were each [propext, Classical.choice, Quot.sound].
No prime bracket proof or definition of prime counting is part of the
formalization. Optimality, counterexamples and the decay theorem are
paper proofs only.

floors.py is an independent convenience check, not verified source:
Python integers compute the displayed numerator and positive denominator
exactly; // floors their scaled ratio even when negative. Output:

    550 266182
    624 200856
    625 199973
    851 463
    852 -419

Pitfalls and limits: the increasing normalized expression does not
alone prove monotonicity of a negative quotient; the proof propagates
only nonnegative targets. A single positive spike misses the negative
shifted contribution at exponent five; disjoint pairs realize both.
Envelope counterexamples need not be perturbations of actual primes.
The exact maximal budgets for actual primes remain undetermined;
the opposite-endpoint constructions give upper obstructions, not
sharp thresholds for that center.

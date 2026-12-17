# Scope and reproduction

The sole analytic input is the unconditional bracket in the question, both strict inequalities with -166 and 406 relative to the five-term S, real arguments from exp(3400) inclusive. Its stated provenance is Fiori, Kadiri and Swidinsky, arXiv:2206.12557v2, (3), plus integration by parts. Checked the version and domain of (3) in /papers/FKS2-2206.12557v2.txt, pp. 1–2 (via /papers/catalogue.json): Li integrated from 2, estimate for x >= 2. The bracket, not a new verification of its derivation or the paper's computations, is taken as granted. No other analytic result, conditional statement or optional library input is used.

New here: the positive-coefficient endpoint criterion for arbitrary one-sided budgets and later cutoffs, its pointwise-information sharpness when nonnegative, numerical transitions and benchmark, and the seven-step obstruction for the true center.

Run in the supplied environment (Lean 4.34.0-rc2, supplied Mathlib search path):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stable.lean
    /usr/bin/python3 check.py

Stable.lean imports Mathlib. Stable.Bracket is exactly the input with an abstract center p, with S written as five terms. Take p to count primes and extend f by zero off the positive reals (Lean functions total on the reals); all sampled arguments are positive. Stable.ident checks the polynomial identity after cancellation; test and persist perform the sign transfer. Stable.transfer combines bracket and perturbation; robust proves the arbitrary q version directly for the log/exp definition Y; benchmark takes the original absolute error and concludes a strict bound 26618238/100000000. tests checks the other numerical inequalities. All four printed dependencies (persist, robust, benchmark, tests) were exactly [propext, Classical.choice, Quot.sound]. The application to π requires supplying Bracket, not a Lean proof of the analytic input.

Proof.md additionally gives the sharpness construction, continuity argument and obstruction as ordinary mathematical proofs. check.py independently evaluates F and the ceiling recurrence using integers and fractions.Fraction, decimals parsed as strings, math.ceil on exact rationals, no floats. gap is the normalized expression before subtracting q; multiplying the difference by t gives M, so each loop computes precisely the next D. Run with assertions enabled. All assertions passed, including both final values -2. Symbolic expansions and approximate exploration were only exploratory; no floating comparisons are needed. No source-to-formal execution claim is made.

Cautions: squaring an upper bracket needs nonnegativity; simply reversing endpoint tests when they fail does not exhibit a counterexample for π. Even using opposite prime extremes for every test ignores that adjacent tests share one prime value. The recurrence enforces that sharing while permitting different perturbations for the separate tests, as required to refute a universal claim. Exact critical budgets for the actual center remain open here; the test for zero at equality gives strict positivity, not by itself a uniform positive margin.

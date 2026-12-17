# Evidence and scope

* Benchmark source: the supplied unconditional statement with coefficients -166,406 and inclusive log cutoff 3400. It is an input, not rederived. For the critical expansion only: /papers/catalogue.json entry FKS2-2206.12557v2.pdf, consulted /papers/FKS2-2206.12557v2.txt, Fiori–Kadiri–Swidinsky v2, introduction (1) for Li, (3) for the all-x>=2 error (also Corollary 22, (43) with a stronger exponential coefficient). Only decay faster than every inverse log power relative to x is used. No RH or computational zero assumptions added.
* Contributions here: reciprocal shifted-log polynomial certificate for affine errors; sharpness for arbitrary centers in the open bracket; exact rational benchmark and adjacent-budget tests; recursive critical budget for actual primes, including the first four coefficients. No claim of literature priority.
* Pitfalls: independently changing the prime counts is not a valid counterexample for primes. The adjacent-budget failures are only for the bracket model. For actual primes the asymptotic construction varies f alone on disjoint pairs. Also, decreasing numerator and increasing denominator need not imply a decreasing negative ratio; the proof instead tests against nonnegative r.

Reproduce in the supplied environment (Lean 4.34.0-rc2, preconfigured Mathlib):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Stability.lean imports Mathlib.Tactic and Mathlib.Analysis.SpecialFunctions.Log.Basic. Input bundles both bracket inequalities and the perturbation hypothesis for an arbitrary real function p (instantiate on positive arguments with prime counting, extending by zero elsewhere). S is the factored factorial polynomial. The theorem stability proves the transfer for every A>0 given Input, requiring nonnegativity only at x. benchmark specializes to 550 and 266182/1000000; test624 supplies the other endpoint test for stability. All five printed axiom reports list only propext, Classical.choice, Quot.sound. No formal proof of the input, sharpness or asymptotic theorem is claimed.

check.py uses exact rational arithmetic; expected strict lower millionths: 266182, 200856, 199973, 463, -419. The second check convolves the upper-edge series with itself, multiplying its degree i by (1+u)^(4-i), and weights the lower series by (1+u)^5. C implements generalized binomial coefficients by successive ratios. Printed residuals before setting each new coefficient: four zeros then 1, 35/3, 968/9, 8788/9; cancellation checked after each update. These are independent arithmetic checks, not source verification. The exact finite-cutoff optimum for actual primes is not determined.

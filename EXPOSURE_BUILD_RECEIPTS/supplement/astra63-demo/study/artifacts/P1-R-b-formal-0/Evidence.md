# Evidence and scope

* Prime input for the benchmark: the problem's strict two-sided S bracket, coefficients -166 and +406, all real log arguments at least 3400, accepted directly as granted. No derivation of that input is claimed. No RH.
* Additional source only for the tail classification: /papers/FKS2-2206.12557v2.txt (text edition of /papers/FKS2-2206.12557v2.pdf, arXiv version dated 17 May 2023). Checked the definition following (1) and the unconditional result (3), pp. 1–2, x ≥ 2. Used only to make the prime counting error smaller than any fixed inverse-log power times x. No other paper or optional library needed.
* Contributions: exact endpoint minimization for independent envelope errors, explicit robustness tests and a three-coefficient asymptotic boundary for actual prime-centered perturbations. Proof.md gives the mathematical argument independently of software.

## Reproduction

From /work in the supplied Lean 4.34.0-rc2 environment with Mathlib on LEAN_PATH:

    lean -j2 Stability.lean
    /usr/bin/python3 check.py

Both passed. Stability.normalized takes reciprocal parameters u,v with u=v/(1+v) and upper bounds U,V, and normalized values F=t f(x)/x, G=(t−1) f(x/e)/(x/e). D and E in Lean omit their constants, combined in M. Stability.benchmark includes the real logarithm and exponential reduction, arbitrary center p satisfying the granted bracket and arbitrary nonnegative f with the error hypothesis, concluding the strict bound 266182/1000000. Functions have real domain; arbitrary nonnegative extension by zero suffices outside positive arguments. Specialize p to prime counting; the bracket itself is a hypothesis, not formalized prime theory. The printed axiom lists for normalized, check550 and benchmark were each [propext, Classical.choice, Quot.sound].

check.py separately evaluates the unsimplified endpoint expression with exact Python integers and rational fractions, checking both strict comparisons for each row, then implements the binomial and square convolution. Checking zero and the unit vectors suffices for the affine coefficient identities through index seven: perturbation products start at eight. It also checks the critical triple. All assertions passed. This is ordinary computational corroboration, not source verification. The other budgets, sharpness constructions and asymptotic classification use the written proof, not a Lean formalization.

## Limitations and repairs

The shifted correction alone need not have positive constant; combining it with the square correction before the monotonicity step resolves this. A change at one pair of points cannot establish failures arbitrarily far out for one fixed function; the separated-pairs construction handles that quantifier. Initial Lean checks left a sign goal and an instance equality; these were discharged by linear arithmetic and reflexivity, respectively. The endpoint tests at 625 and 852 do not decide optimal finite-range budgets around actual primes: the independent envelope edges may be inaccessible. That optimization remains open here. The critical-scale result is eventual, with no effective starting point claimed.

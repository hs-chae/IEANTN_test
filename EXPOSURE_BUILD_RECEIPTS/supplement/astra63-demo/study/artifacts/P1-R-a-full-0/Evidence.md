# Evidence and scope

* Input used as granted, not rederived: the strict pointwise bracket in
  the question, both sides inclusive in the domain x >= exp(3400). The
  Lean instantiation takes it as a hypothesis about any reference p;
  for primes set p(x) to the real count of primes <= x. S in Lean is
  the factored version of the specified five-term sum.
* Additional analytic source only for the critical-budget refinement:
  /papers/FKS2-2206.12557v2.txt, Fiori–Kadiri–Swidinsky arXiv:2206.12557v2,
  pp. 1–2, definition following (1) and bound (3) for x >= 2. Uses Li
  starting at 2 and absolute error <= 9.2211 x sqrt(log x)
  exp(-0.8476 sqrt(log x)). Only applied at x >= exp(10000).
  No RH, network library, or additional paper is required.
* New here: the positive-coefficient endpoint reduction with general
  interval and budget parameters, sharpness relative to interval data,
  threshold tests, and the growing-budget transition with quantitative
  second-order control. Proof.md gives the mathematical argument.
* Checks: exploratory symbolic series and quadratic calculations used
  /usr/bin/python3 with SymPy. Floating polynomial root iteration failed
  to converge; no floating roots are used in the proof. Direct comparisons
  at rational budgets and monotonicity avoid this issue. Merely expanding
  Y asymptotically would not certify the first endpoint; the exact mixed
  z,w polynomial keeps sign control. Necessity for the prime staircase
  cannot be inferred from arbitrary interval examples; the later growing
  budget argument instead uses the actual pointwise minimizer.

## Kernel check

In the supplied environment (Lean 4.34.0-rc2, Mathlib on LEAN_PATH):

    cd /work
    export LEAN_PATH="/work:$LEAN_PATH"
    lean -j2 Stability.lean

Ran successfully. Stability.cancel and inc prove the identity and weak
monotonicity; exactY and transfer connect them to the real-variable
expression, bracket and perturbation. Stability.robust proves the endpoint
rule, benchmark proves the 0.26618238 strict bound, and tests verifies the
other five rows. For each of robust, benchmark and tests, #print axioms
reported exactly [propext, Classical.choice, Quot.sound]. No external
numerical output is consumed. This is a direct mathematical formalization,
not a claim of source-level verification of a computational program.

The interval optimality constructions and critical growth results are
paper proofs only. The precise optimal constant for fixed primes at
budget 550 is not determined here. The doubly critical sign is shown only eventually, without an explicit cutoff.
